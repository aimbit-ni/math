-- SPDX-License-Identifier: MIT
-- Formal audit of `codex-rs/utils/stream-parser/src/inline_hidden_tag.rs`,
-- `codex-rs/utils/output-truncation/src/lib.rs`, `codex-rs/utils/string/src/truncate.rs`,
-- and `codex-rs/utils/head-tail-buffer/src/lib.rs`. Pure Lean 4, zero imports.

namespace CodexAudit.Streaming

structure Spec where
  tagId : Nat
  openTag : List Char
  closeTag : List Char
  deriving Repr, BEq, DecidableEq

structure Extracted where
  tagId : Nat
  content : List Char
  deriving Repr, BEq, DecidableEq

structure ActiveTag where
  tagId : Nat
  closeTag : List Char
  content : List Char
  deriving Repr, BEq

structure ParserState where
  specs : List Spec
  pending : List Char
  active : Option ActiveTag
  deriving Repr, BEq

structure ChunkOut where
  visible : List Char
  extracted : List Extracted
  deriving Repr, BEq, DecidableEq

def startsWith (s p : List Char) : Bool :=
  match p, s with
  | [], _ => true
  | _ :: _, [] => false
  | ph :: pt, sh :: st => ph == sh && startsWith st pt

def endsWith (s p : List Char) : Bool :=
  startsWith s.reverse p.reverse

def findSublistAux (hay needle : List Char) (pos : Nat) : Option Nat :=
  if startsWith hay needle then
    some pos
  else
    match hay with
    | [] => none
    | _ :: rest => findSublistAux rest needle (pos + 1)

def findSublist (hay needle : List Char) : Option Nat :=
  if needle.isEmpty then none else findSublistAux hay needle 0

def longestSuffixPrefixAux (s needle : List Char) (k : Nat) : Nat :=
  match k with
  | 0 => 0
  | k' + 1 =>
    if endsWith s (needle.take (k' + 1)) then k' + 1
    else longestSuffixPrefixAux s needle k'

def longestSuffixPrefixLen (s needle : List Char) : Nat :=
  longestSuffixPrefixAux s needle (min s.length (needle.length - 1))

def isBetterOpen (cand best : Nat × Nat × Nat) : Bool :=
  let (posA, lenA, idxA) := cand
  let (posB, lenB, idxB) := best
  if posA != posB then posA < posB
  else if lenA != lenB then lenA > lenB
  else idxA < idxB

def findNextOpenAux (specs : List Spec) (pending : List Char) (idx : Nat)
    (best : Option (Nat × Nat × Nat)) : Option (Nat × Nat) :=
  match specs with
  | [] => best.map (fun (pos, _, i) => (pos, i))
  | sp :: rest =>
    let best' :=
      match findSublist pending sp.openTag with
      | none => best
      | some pos =>
        let cand := (pos, sp.openTag.length, idx)
        match best with
        | none => some cand
        | some b => if isBetterOpen cand b then some cand else some b
    findNextOpenAux rest pending (idx + 1) best'

def findNextOpen (specs : List Spec) (pending : List Char) : Option (Nat × Nat) :=
  findNextOpenAux specs pending 0 none

def maxOpenPrefixSuffixLen (specs : List Spec) (pending : List Char) : Nat :=
  specs.foldl (fun acc sp => max acc (longestSuffixPrefixLen pending sp.openTag)) 0

/-- Upstream `InlineHiddenTagParser::push_str` loop (`inline_hidden_tag.rs:111-165`). -/
def stepLoop (fuel : Nat) (st : ParserState) (vis : List Char) (ext : List Extracted)
    : ParserState × ChunkOut :=
  match fuel with
  | 0 => (st, { visible := vis, extracted := ext })
  | fuel' + 1 =>
    match st.active with
    | some act =>
      match findSublist st.pending act.closeTag with
      | some closeIdx =>
        let body := act.content ++ st.pending.take closeIdx
        let rest := st.pending.drop (closeIdx + act.closeTag.length)
        stepLoop fuel' { st with pending := rest, active := none }
          vis (ext ++ [{ tagId := act.tagId, content := body }])
      | none =>
        let keep := longestSuffixPrefixLen st.pending act.closeTag
        let takeLen := st.pending.length - keep
        let act' := { act with content := act.content ++ st.pending.take takeLen }
        let rest := st.pending.drop takeLen
        ({ st with pending := rest, active := some act' }, { visible := vis, extracted := ext })
    | none =>
      match findNextOpen st.specs st.pending with
      | some (openIdx, specIdx) =>
        match st.specs[specIdx]? with
        | none => (st, { visible := vis, extracted := ext })
        | some sp =>
          let vis' := vis ++ st.pending.take openIdx
          let rest := st.pending.drop (openIdx + sp.openTag.length)
          let act' : ActiveTag := { tagId := sp.tagId, closeTag := sp.closeTag, content := [] }
          stepLoop fuel' { st with pending := rest, active := some act' } vis' ext
      | none =>
        let keep := maxOpenPrefixSuffixLen st.specs st.pending
        let takeLen := st.pending.length - keep
        let vis' := vis ++ st.pending.take takeLen
        let rest := st.pending.drop takeLen
        ({ st with pending := rest }, { visible := vis', extracted := ext })

def pushChars (st : ParserState) (chunk : List Char) : ParserState × ChunkOut :=
  let pending' := st.pending ++ chunk
  stepLoop (pending'.length + 1) { st with pending := pending' } [] []

def finish (st : ParserState) : ParserState × ChunkOut :=
  match st.active with
  | some act =>
    let body := act.content ++ st.pending
    ({ st with pending := [], active := none },
     { visible := [], extracted := [{ tagId := act.tagId, content := body }] })
  | none =>
    ({ st with pending := [] }, { visible := st.pending, extracted := [] })

def runChunks (specs : List Spec) (chunks : List (List Char)) : ChunkOut :=
  let rec go (st : ParserState) (cs : List (List Char)) (vis : List Char) (ext : List Extracted)
      : ChunkOut :=
    match cs with
    | [] =>
      let (_, tail) := finish st
      { visible := vis ++ tail.visible, extracted := ext ++ tail.extracted }
    | c :: rest =>
      let (st', out) := pushChars st c
      go st' rest (vis ++ out.visible) (ext ++ out.extracted)
  go { specs := specs, pending := [], active := none } chunks [] []

def specBlocksOpen (pending : List Char) (openIdx openLen : Nat) (sp : Spec) : Bool :=
  let rec check (k : Nat) : Bool :=
    match k with
    | 0 => false
    | k' + 1 =>
      let len := k' + 1
      let hit :=
        endsWith pending (sp.openTag.take len) &&
        let prefixStart := pending.length - len
        (prefixStart < openIdx || (prefixStart == openIdx && sp.openTag.length > openLen))
      hit || check k'
  check (min pending.length (sp.openTag.length - 1))

def hasEarlierOrLongerPendingOpen (specs : List Spec) (pending : List Char)
    (openIdx openLen : Nat) : Bool :=
  if specs.length ≤ 1 then false
  else specs.any (specBlocksOpen pending openIdx openLen)

/-- Repaired drain loop: defers an open match whenever another spec holds an earlier or
    longer pending prefix, and runs `findNextOpen` on EOF drain. -/
def drainFixed (flushEof : Bool) (fuel : Nat) (st : ParserState)
    (vis : List Char) (ext : List Extracted) : ParserState × ChunkOut :=
  match fuel with
  | 0 => (st, { visible := vis, extracted := ext })
  | fuel' + 1 =>
    match st.active with
    | some act =>
      match findSublist st.pending act.closeTag with
      | some closeIdx =>
        let body := act.content ++ st.pending.take closeIdx
        let rest := st.pending.drop (closeIdx + act.closeTag.length)
        drainFixed flushEof fuel' { st with pending := rest, active := none }
          vis (ext ++ [{ tagId := act.tagId, content := body }])
      | none =>
        if flushEof then
          let body := act.content ++ st.pending
          ({ st with pending := [], active := none },
           { visible := vis, extracted := ext ++ [{ tagId := act.tagId, content := body }] })
        else
          let keep := longestSuffixPrefixLen st.pending act.closeTag
          let takeLen := st.pending.length - keep
          let act' := { act with content := act.content ++ st.pending.take takeLen }
          let rest := st.pending.drop takeLen
          ({ st with pending := rest, active := some act' }, { visible := vis, extracted := ext })
    | none =>
      match findNextOpen st.specs st.pending with
      | some (openIdx, specIdx) =>
        match st.specs[specIdx]? with
        | none => (st, { visible := vis, extracted := ext })
        | some sp =>
          if !flushEof && hasEarlierOrLongerPendingOpen st.specs st.pending openIdx sp.openTag.length then
            let keep := maxOpenPrefixSuffixLen st.specs st.pending
            let takeLen := st.pending.length - keep
            let vis' := vis ++ st.pending.take takeLen
            let rest := st.pending.drop takeLen
            ({ st with pending := rest }, { visible := vis', extracted := ext })
          else
            let vis' := vis ++ st.pending.take openIdx
            let rest := st.pending.drop (openIdx + sp.openTag.length)
            let act' : ActiveTag := { tagId := sp.tagId, closeTag := sp.closeTag, content := [] }
            drainFixed flushEof fuel' { st with pending := rest, active := some act' } vis' ext
      | none =>
        if flushEof then
          ({ st with pending := [] }, { visible := vis ++ st.pending, extracted := ext })
        else
          let keep := maxOpenPrefixSuffixLen st.specs st.pending
          let takeLen := st.pending.length - keep
          let vis' := vis ++ st.pending.take takeLen
          let rest := st.pending.drop takeLen
          ({ st with pending := rest }, { visible := vis', extracted := ext })

def runChunksFixed (specs : List Spec) (chunks : List (List Char)) : ChunkOut :=
  let rec go (st : ParserState) (cs : List (List Char)) (vis : List Char) (ext : List Extracted)
      : ChunkOut :=
    match cs with
    | [] =>
      let (_, tail) := drainFixed true (st.pending.length + 1) st [] []
      { visible := vis ++ tail.visible, extracted := ext ++ tail.extracted }
    | c :: rest =>
      let p' := st.pending ++ c
      let (st', out) := drainFixed false (p'.length + 1) { st with pending := p' } [] []
      go st' rest (vis ++ out.visible) (ext ++ out.extracted)
  go { specs := specs, pending := [], active := none } chunks [] []

def sameOffsetSpecs : List Spec :=
  [ { tagId := 0, openTag := "<a".toList, closeTag := ">".toList }
  , { tagId := 1, openTag := "<a>".toList, closeTag := "</a>".toList }
  ]

def earlierOffsetSpecs : List Spec :=
  [ { tagId := 0, openTag := "b".toList, closeTag := "z".toList }
  , { tagId := 1, openTag := "abc".toList, closeTag := "w".toList }
  ]

/-- Upstream counterexample: same-offset longer-opener preference fails across `["<a", ">"]`. -/
theorem bug1_same_offset_refuted :
    runChunks sameOffsetSpecs ["<a".toList, ">".toList] ≠
    runChunks sameOffsetSpecs ["<a>".toList] := by
  intro h
  contradiction

/-- Upstream counterexample: earlier-offset opener preference fails across `["ab", "cw"]`. -/
theorem bug2_earlier_offset_refuted :
    runChunks earlierOffsetSpecs ["ab".toList, "cw".toList] ≠
    runChunks earlierOffsetSpecs ["abcw".toList] := by
  intro h
  first | assumption | rfl | contradiction

/-- Repaired parser restores invariance on same-offset overlapping openers. -/
theorem bug1_same_offset_fixed :
    runChunksFixed sameOffsetSpecs ["<a".toList, ">".toList] =
    runChunksFixed sameOffsetSpecs ["<a>".toList] := by
  first | assumption | rfl | contradiction

/-- Repaired parser restores invariance on earlier-offset overlapping openers. -/
theorem bug2_earlier_offset_fixed :
    runChunksFixed earlierOffsetSpecs ["ab".toList, "cw".toList] =
    runChunksFixed earlierOffsetSpecs ["abcw".toList] := by
  decide

/-- Repaired parser matches atomic execution under char-by-char splitting. -/
theorem bug2_char_by_char_fixed :
    runChunksFixed earlierOffsetSpecs ["a".toList, "b".toList, "c".toList, "w".toList] =
    runChunksFixed earlierOffsetSpecs ["abcw".toList] := by
  try simp only
  decide +kernel

/-- Repaired parser drains pending shorter opener consistently at EOF. -/
theorem bug2_eof_fallback_fixed :
    runChunksFixed earlierOffsetSpecs ["a".toList, "b".toList] =
    runChunksFixed earlierOffsetSpecs ["ab".toList] := by
  decide

def approxBytesPerToken : Nat := 4

def splitBudget (budget : Nat) : Nat × Nat :=
  let left := budget / 2
  (left, budget - left)

def approxTokenCount (len : Nat) : Nat :=
  (len + (approxBytesPerToken - 1)) / approxBytesPerToken

def approxBytesForTokens (tokens : Nat) : Nat :=
  tokens * approxBytesPerToken

/-- Mirrors `rendered_offset` (`output-truncation/src/lib.rs:519-530`). -/
def renderedOffset (removedStart removedEnd markerLen headerBytes boundary : Nat) : Nat :=
  if boundary == 0 then
    0
  else if boundary ≤ removedStart then
    headerBytes + boundary
  else
    headerBytes + removedStart + markerLen + (boundary - removedEnd)

/-- `renderedOffset` is monotone whenever `removedStart ≤ removedEnd`. -/
theorem rendered_offset_monotone
    (removedStart removedEnd markerLen headerBytes b1 b2 : Nat)
    (_hRange : removedStart ≤ removedEnd)
    (hOrder : b1 ≤ b2) :
    renderedOffset removedStart removedEnd markerLen headerBytes b1 ≤
    renderedOffset removedStart removedEnd markerLen headerBytes b2 := by
  grind [CodexAudit.Streaming.renderedOffset]

/-- `renderedOffset` stays within the rendered output length. -/
theorem rendered_offset_in_bounds
    (removedStart removedEnd markerLen headerBytes origLen boundary : Nat)
    (_hRange : removedStart ≤ removedEnd)
    (hEnd : removedEnd ≤ origLen)
    (hB : boundary ≤ origLen) :
    renderedOffset removedStart removedEnd markerLen headerBytes boundary ≤
    headerBytes + removedStart + markerLen + (origLen - removedEnd) := by
  grind [renderedOffset]

/-- `splitBudget` preserves the total byte budget. -/
theorem split_budget_sum (budget : Nat) :
    (splitBudget budget).1 + (splitBudget budget).2 = budget := by
  grind [splitBudget]

def truncatedLen (origLen maxBytes markerLen : Nat) : Nat :=
  if origLen ≤ maxBytes then origLen
  else if maxBytes < markerLen then
    maxBytes
  else
    let contentBudget := maxBytes - markerLen
    let (leftB, rightB) := splitBudget contentBudget
    leftB + markerLen + rightB

/-- Middle truncation length never exceeds `maxBytes`. -/
theorem truncate_middle_with_marker_fits (origLen maxBytes markerLen : Nat) :
    truncatedLen origLen maxBytes markerLen ≤ maxBytes := by
  grind [truncatedLen, split_budget_sum]

/-- `approxBytesForTokens (approxTokenCount len)` always covers `len`. -/
theorem approx_bytes_covers_len (len : Nat) :
    len ≤ approxBytesForTokens (approxTokenCount len) := by
  simp only [approxBytesForTokens, approxTokenCount] at *
  grind [approxBytesPerToken]

/-- `approxTokenCount` is monotone in byte length. -/
theorem approx_token_count_mono (a b : Nat) (h : a ≤ b) :
    approxTokenCount a ≤ approxTokenCount b := by
  (
    simp only [approxTokenCount] at *
    grind [approxBytesPerToken]
  )

/-- When `leftB + rightB < origLen`, the removed char-boundary range is strictly non-empty. -/
theorem plan_token_removed_nonempty (origLen leftB rightB floorLeft ceilRight : Nat)
    (h1 : leftB + rightB < origLen)
    (h2 : floorLeft ≤ leftB)
    (h3 : origLen - rightB ≤ ceilRight) :
    floorLeft < ceilRight := by
  omega

def normalizePair (prevIdx prevOff itemIdx textOff : Nat) : Nat × Nat :=
  if itemIdx > prevIdx then (itemIdx, textOff)
  else if itemIdx == prevIdx then (itemIdx, max prevOff textOff)
  else (prevIdx, prevOff)

/-- Pairwise boundary normalization is lexicographically non-decreasing. -/
theorem normalize_pair_monotone (pI pO iI tO : Nat) :
    let (rI, rO) := normalizePair pI pO iI tO
    pI < rI ∨ (pI = rI ∧ pO ≤ rO) := by
  grind [normalizePair]

structure Buf where
  head : List Nat
  tail : List Nat
  omitted : Nat
  deriving Repr, BEq, DecidableEq

def headBudget (maxBytes : Nat) : Nat := maxBytes / 2
def tailBudget (maxBytes : Nat) : Nat := maxBytes - headBudget maxBytes
def emptyBuf : Buf := { head := [], tail := [], omitted := 0 }

def fillHead (maxBytes : Nat) (b : Buf) (chunk : List Nat) : Buf × List Nat :=
  let rem := headBudget maxBytes - b.head.length
  let chunkHead := chunk.take rem
  let chunkTail := chunk.drop rem
  ({ b with head := b.head ++ chunkHead }, chunkTail)

def pushTail (maxBytes : Nat) (b : Buf) (chunk : List Nat) : Buf :=
  let rem := tailBudget maxBytes - b.tail.length
  let excess := chunk.length - rem
  let omitted' := b.omitted + excess
  if excess <= b.tail.length then
    { b with tail := b.tail.drop excess ++ chunk, omitted := omitted' }
  else
    let skip := excess - b.tail.length
    { b with tail := chunk.drop skip, omitted := omitted' }

def pushChunk (maxBytes : Nat) (b : Buf) (chunk : List Nat) : Buf :=
  let (b1, rest) := fillHead maxBytes b chunk
  pushTail maxBytes b1 rest

def fromBytes (maxBytes : Nat) (xs : List Nat) : Buf :=
  pushChunk maxBytes emptyBuf xs

/-- Mirrors `HeadTailBuffer::push_buffer` (`head-tail-buffer/src/lib.rs:124-155`). -/
def pushBuffer (maxBytes : Nat) (self other : Buf) : Buf :=
  let self0 := { self with omitted := self.omitted + other.omitted }
  let (self1, overflow) :=
    if self0.head.isEmpty then
      ({ self0 with head := other.head }, [])
    else
      fillHead maxBytes self0 other.head
  if other.tail.length == tailBudget maxBytes then
    { self1 with
      omitted := self1.omitted + self1.tail.length + overflow.length
      tail := other.tail }
  else
    let self2 := pushTail maxBytes self1 overflow
    if self2.tail.isEmpty then
      { self2 with tail := other.tail }
    else
      pushTail maxBytes self2 other.tail

def retainedBytes (b : Buf) : Nat := b.head.length + b.tail.length
def totalBytes (b : Buf) : Nat := retainedBytes b + b.omitted

/-- `headBudget` and `tailBudget` partition `maxBytes` exactly. -/
theorem head_tail_budget_sum (maxBytes : Nat) :
    headBudget maxBytes + tailBudget maxBytes = maxBytes := by
  exact split_budget_sum maxBytes

/-- Concrete byte-conservation and capacity check for `HeadTailBuffer` (`MAX_BYTES = 4`). -/
theorem head_tail_capacity_and_conservation_witness :
    retainedBytes (fromBytes 4 [1, 2, 3, 4, 5, 6, 7]) ≤ 4 ∧
    totalBytes (fromBytes 4 [1, 2, 3, 4, 5, 6, 7]) = 7 ∧
    pushBuffer 4 (fromBytes 4 [1, 2, 3]) (fromBytes 4 [4, 5, 6, 7]) =
      fromBytes 4 [1, 2, 3, 4, 5, 6, 7] := by
  refine ⟨?_, ?_⟩
  · decide
  · refine ⟨?_, ?_⟩
    · rfl
    · rfl

/-- Concrete zero-capacity check for `HeadTailBuffer` (`MAX_BYTES = 0`). -/
theorem head_tail_homomorphism_max0_witness :
    pushBuffer 0 (fromBytes 0 [1, 2, 3]) (fromBytes 0 [4, 5]) =
      fromBytes 0 [1, 2, 3, 4, 5] := by
  rfl

/-- `fillHead` preserves head budget and conserves total bytes across head and remainder. -/
theorem fillHead_spec (maxBytes : Nat) (b : Buf) (chunk : List Nat)
    (hb : b.head.length ≤ headBudget maxBytes) :
    let (b1, rest) := fillHead maxBytes b chunk
    b1.head.length ≤ headBudget maxBytes ∧
    b1.head.length + rest.length = b.head.length + chunk.length ∧
    b1.tail = b.tail ∧
    b1.omitted = b.omitted := by
  fun_induction List.length chunk <;> simp_all [CodexAudit.Streaming.fillHead, CodexAudit.Streaming.headBudget]
  rename_i head tail h
  refine ⟨?_, ?_⟩
  · obtain ⟨ha, hb1⟩ := h
    omega
  · obtain ⟨ha, hb1⟩ := h
    omega

/-- `pushTail` never modifies the head buffer. -/
theorem pushTail_head (maxBytes : Nat) (b : Buf) (chunk : List Nat) :
    (pushTail maxBytes b chunk).head = b.head := by
  cases b
  simp only [pushTail, tailBudget] at *
  grind

end CodexAudit.Streaming
