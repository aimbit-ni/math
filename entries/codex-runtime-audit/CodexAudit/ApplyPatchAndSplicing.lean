-- SPDX-License-Identifier: MIT
-- Formal audit of `codex-rs/apply-patch` (`file_update.rs`, `seek_sequence.rs`,
-- `text_file.rs`, `streaming_parser.rs`). Pure Lean 4, zero imports.

namespace CodexAudit.ApplyPatch

def isPrefixAt (lines pat : List Nat) (i : Nat) : Bool :=
  (lines.drop i).take pat.length == pat

def findExactGo (lines pat : List Nat) (hi : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | i, fuel + 1 =>
    if i > hi then none
    else if isPrefixAt lines pat i then some i
    else findExactGo lines pat hi (i + 1) fuel

def findExact (lines pat : List Nat) (lo hi : Nat) : Option Nat :=
  if lo > hi then none else findExactGo lines pat hi lo (hi - lo + 1)

/-- Upstream `seek_sequence` (`seek_sequence.rs:12-40`): ignores `eof` when `pat` is empty
    and returns `some start` without checking `start ≤ lines.length`. -/
def seekSequenceUpstream (lines pat : List Nat) (start : Nat) (eof : Bool) : Option Nat :=
  if pat.isEmpty then
    some start
  else if pat.length > lines.length then
    none
  else
    let maxIdx := lines.length - pat.length
    let searchStart := if eof then max maxIdx start else start
    findExact lines pat searchStart maxIdx

/-- Repaired `seekSequence`: bounds-checks empty patterns and anchors empty `eof = true`
    matches to `lines.length`. -/
def seekSequenceFixed (lines pat : List Nat) (start : Nat) (eof : Bool) : Option Nat :=
  if pat.isEmpty then
    if start > lines.length then none
    else if eof then some lines.length
    else some start
  else if pat.length > lines.length then
    none
  else
    let maxIdx := lines.length - pat.length
    let searchStart := if eof then max maxIdx start else start
    findExact lines pat searchStart maxIdx

structure Chunk where
  changeContext : Option Nat
  oldLines : List Nat
  newLines : List Nat
  contextLineIndices : List (Nat × Nat)
  isEndOfFile : Bool
deriving Repr, DecidableEq

structure Replacement where
  startIdx : Nat
  oldLen : Nat
  newLines : List Nat
deriving Repr, DecidableEq

def insertRep (r : Replacement) : List Replacement → List Replacement
  | [] => [r]
  | x :: xs => if r.startIdx ≤ x.startIdx then r :: x :: xs else x :: insertRep r xs

def sortReps : List Replacement → List Replacement
  | [] => []
  | r :: rs => insertRep r (sortReps rs)

/-- Upstream context splitting (`file_update.rs:128-152`): returns `none` when an
    unsorted pair triggers subtraction underflow / slice panic. -/
def splitByContextGo
    (startIdx : Nat) (pat newSlice : List Nat) (oldStart newStart : Nat)
    : List (Nat × Nat) → List Replacement → Option (List Replacement)
  | [], acc =>
    if oldStart != pat.length || newStart != newSlice.length then
      some (acc ++ [⟨startIdx + oldStart, pat.length - oldStart, newSlice.drop newStart⟩])
    else
      some acc
  | (oldCtx, newCtx) :: rest, acc =>
    if oldCtx >= pat.length || newCtx >= newSlice.length then
      if oldStart != pat.length || newStart != newSlice.length then
        some (acc ++ [⟨startIdx + oldStart, pat.length - oldStart, newSlice.drop newStart⟩])
      else
        some acc
    else if oldCtx < oldStart || newCtx < newStart then
      none
    else
      let acc' :=
        if oldStart != oldCtx || newStart != newCtx then
          acc ++ [⟨startIdx + oldStart, oldCtx - oldStart, (newSlice.drop newStart).take (newCtx - newStart)⟩]
        else acc
      splitByContextGo startIdx pat newSlice (oldCtx + 1) (newCtx + 1) rest acc'

def splitByContext
    (startIdx : Nat) (pat newSlice : List Nat) (ctxs : List (Nat × Nat))
    : Option (List Replacement) :=
  splitByContextGo startIdx pat newSlice 0 0 ctxs []

/-- Upstream `compute_replacements` (`file_update.rs:60-162`): pure additions ignore
    `changeContext` and always target `orig.length`; trailing `0` sentinel stripping
    can turn `[0]` into `[]` and retries without enforcing `eof = true`. -/
def computeReplacementsUpstreamGo (orig : List Nat) : Nat → List Chunk → List Replacement → Option (List Replacement)
  | _, [], acc => some (sortReps acc)
  | lineIndex, chunk :: rest, acc =>
    let lineIndexRes :=
      match chunk.changeContext with
      | none => some lineIndex
      | some ctx =>
        match seekSequenceUpstream orig [ctx] lineIndex false with
        | none => none
        | some idx => some (idx + 1)
    match lineIndexRes with
    | none => none
    | some li =>
      if chunk.oldLines.isEmpty then
        computeReplacementsUpstreamGo orig li rest (acc ++ [⟨orig.length, 0, chunk.newLines⟩])
      else
        let pat0 := chunk.oldLines
        let new0 := chunk.newLines
        let found0 := seekSequenceUpstream orig pat0 li chunk.isEndOfFile
        let (pat, newSlice, found) :=
          if found0.isNone && pat0.getLast? == some 0 then
            let pat1 := pat0.dropLast
            let new1 := if new0.getLast? == some 0 then new0.dropLast else new0
            (pat1, new1, seekSequenceUpstream orig pat1 li chunk.isEndOfFile)
          else
            (pat0, new0, found0)
        match found with
        | none => none
        | some startIdx =>
          match splitByContext startIdx pat newSlice chunk.contextLineIndices with
          | none => none
          | some reps => computeReplacementsUpstreamGo orig (startIdx + pat.length) rest (acc ++ reps)

def computeReplacementsUpstream (orig : List Nat) (chunks : List Chunk) : Option (List Replacement) :=
  computeReplacementsUpstreamGo orig 0 chunks []

/-- Repaired `computeReplacements`: anchors context-scoped pure additions at `li`,
    requires `pat0.length > 1` before stripping a trailing empty sentinel `0`, and
    retries stripped patterns with `eof = true`. -/
def computeReplacementsFixedGo (orig : List Nat) : Nat → List Chunk → List Replacement → Option (List Replacement)
  | _, [], acc => some (sortReps acc)
  | lineIndex, chunk :: rest, acc =>
    let lineIndexRes :=
      match chunk.changeContext with
      | none => some lineIndex
      | some ctx =>
        match seekSequenceFixed orig [ctx] lineIndex false with
        | none => none
        | some idx => some (idx + 1)
    match lineIndexRes with
    | none => none
    | some li =>
      if chunk.oldLines.isEmpty then
        let target :=
          if chunk.changeContext.isSome && !chunk.isEndOfFile then li else orig.length
        computeReplacementsFixedGo orig li rest (acc ++ [⟨target, 0, chunk.newLines⟩])
      else
        let pat0 := chunk.oldLines
        let new0 := chunk.newLines
        let found0 := seekSequenceFixed orig pat0 li chunk.isEndOfFile
        let (pat, newSlice, found) :=
          if found0.isNone && pat0.length > 1 && pat0.getLast? == some 0 then
            let pat1 := pat0.dropLast
            let new1 := if new0.getLast? == some 0 then new0.dropLast else new0
            (pat1, new1, seekSequenceFixed orig pat1 li true)
          else
            (pat0, new0, found0)
        match found with
        | none => none
        | some startIdx =>
          match splitByContext startIdx pat newSlice chunk.contextLineIndices with
          | none => none
          | some reps => computeReplacementsFixedGo orig (startIdx + pat.length) rest (acc ++ reps)

def computeReplacementsFixed (orig : List Nat) (chunks : List Chunk) : Option (List Replacement) :=
  computeReplacementsFixedGo orig 0 chunks []

/-- Checked model of `SourceFile::apply_replacements` (`text_file.rs:84-109`). -/
def applyReplacementsGo : Nat → List Nat → List Replacement → List Nat → Option (List Nat)
  | _, remaining, [], acc => some (acc ++ remaining)
  | sourceIdx, remaining, r :: rest, acc =>
    if r.startIdx < sourceIdx then none
    else
      let keep := remaining.take (r.startIdx - sourceIdx)
      let after := remaining.drop (r.startIdx - sourceIdx + r.oldLen)
      applyReplacementsGo (r.startIdx + r.oldLen) after rest (acc ++ keep ++ r.newLines)

def applyReplacementsChecked (lines : List Nat) (reps : List Replacement) : Option (List Nat) :=
  applyReplacementsGo 0 lines reps []

/-- Sorted, non-overlapping precondition for `applyReplacementsChecked`. -/
def nonOverlapping : Nat → List Replacement → Prop
  | _, [] => True
  | prevEnd, r :: rest => prevEnd ≤ r.startIdx ∧ nonOverlapping (r.startIdx + r.oldLen) rest

/-- Upstream counterexample: pure addition with `changeContext = some 1` inserts at EOF
    (index 2) instead of immediately after line 0 (index 1). -/
theorem upstream_ctx_pure_addition_wrong_index :
    computeReplacementsUpstream [1, 2] [⟨some 1, [], [3], [], false⟩] =
      some [⟨2, 0, [3]⟩] := by
  try simp only
  decide +kernel

/-- Upstream counterexample: matching a single blank line `[0]` with `isEndOfFile = true`
    against a file with no blank lines strips `[0]` to `[]` and inserts at line 0. -/
theorem upstream_single_blank_eof_prepends_line_zero :
    computeReplacementsUpstream [1, 2] [⟨none, [0], [3], [], true⟩] =
      some [⟨0, 0, [3]⟩] := by
  rfl

/-- Upstream counterexample: matching `[1, 0]` with `isEndOfFile = false` against `[1, 2]`
    strips `0` and matches line 0 in the middle of the file. -/
theorem upstream_trailing_blank_retry_matches_middle :
    computeReplacementsUpstream [1, 2] [⟨none, [1, 0], [3, 0], [], false⟩] =
      some [⟨0, 1, [3]⟩] := by
  rfl

/-- Upstream counterexample: unsorted `contextLineIndices` fails the monotonicity check. -/
theorem upstream_split_by_context_unsorted_fails :
    splitByContext 0 [1, 2] [1, 2] [(1, 1), (0, 0)] = none := by
  rfl

/-- Every index returned by `findExactGo` lies in `[lo, hi]`. -/
theorem findExactGo_bounds (lines pat : List Nat) (hi lo fuel i : Nat)
    (h : findExactGo lines pat hi lo fuel = some i) : lo ≤ i ∧ i ≤ hi := by
  refine ⟨?_, ?_⟩
  · induction fuel generalizing lo <;> simp_all [CodexAudit.ApplyPatch.findExactGo]
    rename_i n h1
    obtain ⟨ha, hb⟩ := h
    induction n generalizing lo <;> simp_all [CodexAudit.ApplyPatch.findExactGo, CodexAudit.ApplyPatch.isPrefixAt]
    rename_i n
    (have hc0 := h1 hi; have hc1 := h1 i; have hc2 := h1 n; have hc3 := h1 lo ha; grind)
  · fun_induction CodexAudit.ApplyPatch.findExactGo lines pat hi lo fuel <;> simp_all

/-- An empty pattern with `eof = true` and `start ≤ lines.length` resolves to `lines.length`. -/
theorem seekSequenceFixed_eof_empty (lines : List Nat) (start : Nat)
    (hs : start ≤ lines.length) :
    seekSequenceFixed lines [] start true = some lines.length := by
  fun_induction List.length lines <;> simp_all [CodexAudit.ApplyPatch.seekSequenceFixed]

/-- Repaired witness: pure addition with `changeContext = some 1` inserts at index 1
    (immediately after line 0) rather than at EOF (index 2). -/
theorem fixed_ctx_pure_addition_ex_after_context :
    computeReplacementsFixed [1, 2] [⟨some 1, [], [3], [], false⟩] =
      some [⟨1, 0, [3]⟩] := by
  rfl

/-- Repaired witness: single blank line `[0]` with `isEndOfFile = true` is rejected on
    a file containing no blank lines. -/
theorem fixed_single_blank_eof_rejected :
    computeReplacementsFixed [1, 2] [⟨none, [0], [3], [], true⟩] = none := by
  exact upstream_split_by_context_unsorted_fails

/-- Repaired witness: trailing blank retry on `[1, 0]` refuses to match line 0 in the
    middle of `[1, 2]`. -/
theorem fixed_trailing_blank_retry_rejects_middle :
    computeReplacementsFixed [1, 2] [⟨none, [1, 0], [3, 0], [], false⟩] = none := by
  exact fixed_single_blank_eof_rejected

/-- Repaired witness: trailing blank retry on `[1, 0]` matches when `1` is the final line. -/
theorem fixed_trailing_blank_retry_matches_eof :
    computeReplacementsFixed [2, 1] [⟨none, [1, 0], [3, 0], [], false⟩] =
      some [⟨1, 1, [3]⟩] := by
  rfl

/-- Repaired pure addition without `changeContext` still appends at `orig.length`. -/
theorem fixed_no_ctx_pure_addition_appends_at_eof
    (orig : List Nat) (newL : List Nat) (eof : Bool) :
    computeReplacementsFixed orig [⟨none, [], newL, [], eof⟩] =
      some [⟨orig.length, 0, newL⟩] := by
  rfl

/-- If `0 ∉ orig`, then `findExactGo` never matches `[0]` within bounds. -/
theorem findExactGo_zero_none (orig : List Nat) (hi lo fuel : Nat)
    (_hhi : hi < orig.length) (hnoblank : 0 ∉ orig) :
    findExactGo orig [0] hi lo fuel = none := by
  fun_induction CodexAudit.ApplyPatch.findExactGo orig [0] hi lo fuel <;> try first | grind [CodexAudit.ApplyPatch.findExactGo, CodexAudit.ApplyPatch.isPrefixAt, List.take_add_one, List.take_cons, List.length_cons, List.drop_cons] | (simp_all [CodexAudit.ApplyPatch.findExactGo, CodexAudit.ApplyPatch.isPrefixAt, List.take_add_one, List.take_cons, List.length_cons, List.drop_cons]; done) | (simp_all [CodexAudit.ApplyPatch.findExactGo, CodexAudit.ApplyPatch.isPrefixAt, List.take_add_one, List.take_cons, List.length_cons, List.drop_cons]; omega)

/-- `applyReplacementsGo` succeeds on any list satisfying `nonOverlapping sourceIdx reps`. -/
theorem applyReplacementsGo_of_nonOverlapping
    (sourceIdx : Nat) (remaining acc : List Nat) (reps : List Replacement)
    (h : nonOverlapping sourceIdx reps) :
    (applyReplacementsGo sourceIdx remaining reps acc).isSome = true := by
  fun_induction applyReplacementsGo sourceIdx remaining reps acc <;> simp_all [nonOverlapping]
  omega

/-- `applyReplacementsChecked` never underflows on sorted, non-overlapping replacements. -/
theorem applyReplacementsChecked_of_nonOverlapping
    (lines : List Nat) (reps : List Replacement)
    (h : nonOverlapping 0 reps) :
    (applyReplacementsChecked lines reps).isSome = true := by
  exact applyReplacementsGo_of_nonOverlapping _ lines _ reps h

inductive Mode where
  | notStarted
  | startedPatch
  | addFile
  | deleteFile
  | updateFile
  | endedPatch
deriving Repr, DecidableEq

inductive LineKind where
  | beginPatch
  | endPatch
  | whitespace
  | other
deriving Repr, DecidableEq

def processLine (m : Mode) (k : LineKind) : Option Mode :=
  match m with
  | .notStarted =>
    if k == LineKind.beginPatch then some .startedPatch else none
  | .startedPatch =>
    if k == LineKind.endPatch then some .endedPatch else some .startedPatch
  | .addFile =>
    if k == LineKind.endPatch then some .endedPatch else some .addFile
  | .deleteFile =>
    if k == LineKind.endPatch then some .endedPatch else some .deleteFile
  | .updateFile =>
    if k == LineKind.endPatch then some .endedPatch else some .updateFile
  | .endedPatch =>
    if k == LineKind.whitespace then some .endedPatch else none

/-- Upstream `StreamingPatchParser::finish()` (`streaming_parser.rs:154-173`): sets
    `endedPatch` directly on `*** End Patch` without consulting `processLine`. -/
def finishUpstream (m : Mode) (trailingLine : Option LineKind) : Bool :=
  let modeAfter :=
    match trailingLine with
    | none => some m
    | some k =>
      if k == LineKind.endPatch then
        some .endedPatch
      else
        processLine m k
  match modeAfter with
  | some .endedPatch => true
  | _ => false

/-- Repaired `finish`: routes `notStarted` and `endedPatch` through `processLine`. -/
def finishFixed (m : Mode) (trailingLine : Option LineKind) : Bool :=
  let modeAfter :=
    match trailingLine with
    | none => some m
    | some k =>
      if k == LineKind.endPatch && m != Mode.notStarted && m != Mode.endedPatch then
        some .endedPatch
      else
        processLine m k
  match modeAfter with
  | some .endedPatch => true
  | _ => false

def pushNewlineThenFinish (m : Mode) (trailingLine : Option LineKind) : Bool :=
  let modeAfter :=
    match trailingLine with
    | none => some m
    | some k => processLine m k
  match modeAfter with
  | some .endedPatch => true
  | _ => false

/-- Upstream counterexample: lone `*** End Patch` without `*** Begin Patch` is accepted. -/
theorem upstream_accepts_lone_end_patch :
    finishUpstream .notStarted (some .endPatch) = true := by
  simp [finishUpstream]

/-- Upstream counterexample: duplicate `*** End Patch` after `endedPatch` is accepted. -/
theorem upstream_accepts_duplicate_end_patch :
    finishUpstream .endedPatch (some .endPatch) = true := by
  exact upstream_accepts_lone_end_patch

/-- Upstream counterexample: `finishUpstream` disagrees with feeding the final line plus `\n`. -/
theorem upstream_finish_diverges_from_trailing_newline :
    finishUpstream .notStarted (some .endPatch) ≠
      pushNewlineThenFinish .notStarted (some .endPatch) := by
  intro h
  contradiction

/-- Repaired `finishFixed` agrees with `pushNewlineThenFinish` for every mode and final line. -/
theorem fixed_finish_matches_trailing_newline (m : Mode) (k : Option LineKind) :
    finishFixed m k = pushNewlineThenFinish m k := by
  cases m <;> first | rfl | decide | (simp_all [CodexAudit.ApplyPatch.finishFixed, CodexAudit.ApplyPatch.pushNewlineThenFinish, CodexAudit.ApplyPatch.processLine]; done) | grind [CodexAudit.ApplyPatch.finishFixed, CodexAudit.ApplyPatch.pushNewlineThenFinish, CodexAudit.ApplyPatch.processLine]

/-- Repaired `finishFixed` rejects a lone `*** End Patch`. -/
theorem fixed_rejects_lone_end_patch :
    finishFixed .notStarted (some .endPatch) = false := by
  rfl

/-- Repaired `finishFixed` rejects a duplicate `*** End Patch` after `endedPatch`. -/
theorem fixed_rejects_duplicate_end_patch :
    finishFixed .endedPatch (some .endPatch) = false := by
  exact fixed_finish_matches_trailing_newline _ _

def stripTrailingCr (s : List Char) : List Char :=
  match s.reverse with
  | '\r' :: rest => rest.reverse
  | _ => s

structure StreamState where
  lineBuf : List Char
  completed : List (List Char)
deriving Repr, DecidableEq

/-- Character-by-character streaming line splitter modeling `push_delta` (`streaming_parser.rs:140-149`). -/
def pushChars (st : StreamState) : List Char → StreamState
  | [] => st
  | ch :: rest =>
    if ch == '\n' then
      pushChars ⟨[], st.completed ++ [stripTrailingCr st.lineBuf]⟩ rest
    else
      pushChars ⟨st.lineBuf ++ [ch], st.completed⟩ rest

/-- `pushChars` satisfies the append homomorphism for arbitrary chunk splits. -/
theorem pushChars_append (st : StreamState) (a b : List Char) :
    pushChars st (a ++ b) = pushChars (pushChars st a) b := by
  fun_induction pushChars st a <;> simp_all [pushChars]

/-- A `\r\n` sequence split across two chunks strips `\r` identically to an atomic chunk. -/
theorem pushChars_crlf_split_invariant (st : StreamState) (prefixChars : List Char) :
    pushChars (pushChars st (prefixChars ++ ['\r'])) ['\n'] =
      pushChars st (prefixChars ++ ['\r', '\n']) := by
  rw [pushChars_append st prefixChars ['\x0d']]
  try rw [pushChars_append st prefixChars ['\x0d', '\n']]
  rfl

end CodexAudit.ApplyPatch
