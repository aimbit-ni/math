-- SPDX-License-Identifier: MIT
import XAlgoAudit.Basic
import Mathlib.Data.List.Basic

/-! The cache envelope carries an opaque protobuf suffix. The separate binary
reader below starts after parsing the signed, big-endian length field. -/
namespace XAlgoAudit.Labels

abbrev Byte := Fin 256
abbrev Bytes := List Byte

structure Octets where
  a : Byte
  b : Byte
  c : Byte
  d : Byte
  e : Byte
  f : Byte
  g : Byte
  h : Byte
  deriving DecidableEq

def octet (n : ℕ) : Byte := Fin.ofNat 256 n

def little (n : ℕ) : Octets :=
  ⟨octet n, octet (n / 256), octet (n / 65536), octet (n / 16777216),
   octet (n / 4294967296), octet (n / 1099511627776),
   octet (n / 281474976710656), octet (n / 72057594037927936)⟩

def unsigned (w : Octets) : ℕ :=
  w.a.val + 256 * w.b.val + 65536 * w.c.val + 16777216 * w.d.val +
  4294967296 * w.e.val + 1099511627776 * w.f.val +
  281474976710656 * w.g.val + 72057594037927936 * w.h.val

def bits (t : ℤ) := (if t < 0 then t + 18446744073709551616 else t).toNat

def signed (n : ℕ) : ℤ :=
  if n < 9223372036854775808 then n else (n : ℤ) - 18446744073709551616

theorem octet_residue (n : ℕ) : (octet n).val = n % 256 := by rfl

theorem little_inverse (n : ℕ) (h : n < 18446744073709551616) :
    unsigned (little n) = n := by
      simp only [XAlgoAudit.Labels.unsigned, XAlgoAudit.Labels.little, XAlgoAudit.Labels.octet_residue]
      omega

theorem bits_range (t : ℤ) (lo : -9223372036854775808 ≤ t) (hi : t < 9223372036854775808) :
    bits t < 18446744073709551616 := by
      have range : 0 ≤ t + 18446744073709551616 ∧ t < 9223372036854775808 :=
        ⟨by linarith [lo], hi⟩
      unfold bits
      split <;> omega

theorem signed_inverse (t : ℤ) (lo : -9223372036854775808 ≤ t) (hi : t < 9223372036854775808) :
    signed (bits t) = t := by grind [XAlgoAudit.Labels.signed, XAlgoAudit.Labels.bits]

theorem timestamp_roundtrip (t : ℤ) (lo : -9223372036854775808 ≤ t)
    (hi : t < 9223372036854775808) :
    signed (unsigned (little (bits t))) = t := by simp only [XAlgoAudit.Labels.little_inverse _ (XAlgoAudit.Labels.bits_range _ lo hi), XAlgoAudit.Labels.signed_inverse _ lo hi]

/-- Only instantiated when the label map is nonempty. -/
inductive Record where
  | plain (payload : Bytes)
  | timed (expiry : Octets) (payload : Bytes)
  deriving DecidableEq

def encode : Record → Bytes
  | .plain xs => 0 :: xs
  | .timed w xs => 1 :: w.a :: w.b :: w.c :: w.d :: w.e :: w.f :: w.g :: w.h :: xs

/-- Strict parser for the image of the encoder. The actual cache accessors
are total and are modeled separately by wire and minBytes. -/
def decode : Bytes → Option Record
  | [] => none
  | tag :: xs =>
    if tag = 0 then some (.plain xs)
    else if tag = 1 then
      match xs with
      | a :: b :: c :: d :: e :: f :: g :: h :: tail => some (.timed ⟨a,b,c,d,e,f,g,h⟩ tail)
      | _ => none
    else none

def wire (xs : Bytes) := xs.drop (if xs.head? = some 1 then 9 else 1)

def minBytes (xs : Bytes) : Option Bytes :=
  if xs.head? = some 1 ∧ 9 ≤ xs.length then some ((xs.drop 1).take 8) else none

theorem decode_encode (r : Record) : decode (encode r) = some r := by cases r <;> rfl

theorem encoding_injective (x y : Record) (h : encode x = encode y) : x = y := by grind [XAlgoAudit.Labels.decode_encode]

theorem canonical_recovery (r : Record) (xs : Bytes) (h : xs = encode r) :
    (decode xs).map encode = some xs := by
      subst h
      cases r <;> rfl

theorem timed_accessors (w : Octets) (xs : Bytes) :
    wire (encode (.timed w xs)) = xs ∧
    minBytes (encode (.timed w xs)) = some [w.a,w.b,w.c,w.d,w.e,w.f,w.g,w.h] := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

theorem plain_accessors (xs : Bytes) :
    wire (encode (.plain xs)) = xs ∧ minBytes (encode (.plain xs)) = none := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

theorem header_sizes (w : Octets) (xs : Bytes) :
    (encode (.timed w xs)).length = (encode (.plain xs)).length + 8 := by rfl

theorem unknown_tag (tag : Byte) (xs : Bytes) (h : tag ≠ 0) (k : tag ≠ 1) :
    decode (tag :: xs) = none ∧ wire (tag :: xs) = xs := by
      refine ⟨?_, ?_⟩
      · simp_all [XAlgoAudit.Labels.decode]
      · simp_all [XAlgoAudit.Labels.wire]

theorem short_minimum (xs : Bytes) (h : xs.length < 8) :
    minBytes (1 :: xs) = none ∧ wire (1 :: xs) = [] := by
      refine ⟨?_, ?_⟩
      · fun_induction List.length xs <;> simp_all [XAlgoAudit.Labels.minBytes]
        rename_i head tail
        omega
      · fun_induction List.length xs <;> simp_all [XAlgoAudit.Labels.wire]
        rename_i head tail h1
        omega

/-- BinaryReader::bytes after i32 conversion. The second component is the unread suffix. -/
def readField (len : ℤ) (xs : Bytes) : Option (Bytes × Bytes) :=
  if 0 ≤ len ∧ len ≤ 104857600 ∧ len.toNat ≤ xs.length then
    some (xs.take len.toNat, xs.drop len.toNat)
  else none

theorem field_roundtrip (body rest : Bytes) (h : body.length ≤ 104857600) :
    readField body.length (body ++ rest) = some (body,rest) := by
      unfold XAlgoAudit.Labels.readField at *
      split_ifs at * <;> simp_all

theorem negative_length (len : ℤ) (xs : Bytes) (h : len < 0) :
    readField len xs = none := by
      unfold XAlgoAudit.Labels.readField at *
      split_ifs at * <;> first | omega | simp_all

theorem truncated_field (len : ℤ) (xs : Bytes) (h : (xs.length : ℤ) < len) :
    readField len xs = none := by
      unfold XAlgoAudit.Labels.readField at *
      split_ifs at * <;> first | omega | simp_all

theorem oversized_field (len : ℤ) (xs : Bytes) (h : 104857600 < len) :
    readField len xs = none := by
      unfold XAlgoAudit.Labels.readField at *
      split_ifs at * <;> first | omega | simp_all

theorem field_partition (len : ℤ) (xs a b : Bytes) (h : readField len xs = some (a,b)) :
    a ++ b = xs := by grind [XAlgoAudit.Labels.readField, List.take_append_drop]

/-- Offset-binary integer represented by the sign-flipped big-endian key. -/
def keyCode (k : ℤ) := (k + 2147483648).toNat
def keyValue (n : ℕ) := (n : ℤ) - 2147483648

theorem key_roundtrip (k : ℤ) (h : -2147483648 ≤ k) : keyValue (keyCode k) = k := by grind [XAlgoAudit.Labels.keyValue, XAlgoAudit.Labels.keyCode]

theorem key_order (x y : ℤ) (hx : -2147483648 ≤ x) (hy : -2147483648 ≤ y) :
    keyCode x < keyCode y ↔ x < y := by
      constructor
      · intro h
        simp_all [XAlgoAudit.Labels.keyCode]
      · intro h
        grind [XAlgoAudit.Labels.keyCode]

/-- Single wrapping correction suffices for the difference of two signed 64-bit inputs. -/
def wrapDiff (expiry now : ℤ) : ℤ :=
  let d := expiry - now
  if d < -9223372036854775808 then d + 18446744073709551616
  else if 9223372036854775808 ≤ d then d - 18446744073709551616 else d

def live (expiry : Option ℤ) (now : ℤ) : Prop :=
  match expiry with
  | none => True
  | some t => 0 < wrapDiff t now

theorem nonnegative_clock (e n : ℤ) (he : 0 ≤ e) (hn : 0 ≤ n)
    (ue : e < 9223372036854775808) (un : n < 9223372036854775808) :
    live (some e) n ↔ n < e := by
      constructor
      · intro h
        (simp only [XAlgoAudit.Labels.live, XAlgoAudit.Labels.wrapDiff] at *; split_ifs at * <;> omega)
      · intro h
        (simp only [XAlgoAudit.Labels.live, XAlgoAudit.Labels.wrapDiff] at *; split_ifs at * <;> omega)

theorem expiry_equality (t : ℤ) : ¬ live (some t) t := by
  intro h
  simp only [XAlgoAudit.Labels.live, XAlgoAudit.Labels.wrapDiff] at *
  split_ifs at * <;> omega

theorem wraps_at_minimum :
    live (some (-9223372036854775808)) 10000 ∧
    ¬ live (some 9223372036854775807) (-1) := by
      refine ⟨?_, ?_⟩
      · (simp only [XAlgoAudit.Labels.live, XAlgoAudit.Labels.wrapDiff] at *; split_ifs at * <;> omega)
      · intro h
        contradiction

theorem minimum_certificate (m e n : ℤ) (hn : 0 ≤ n) (hm : n < m)
    (he : m ≤ e) (u : e < 9223372036854775808) : live (some e) n := by
      simp only [XAlgoAudit.Labels.live, XAlgoAudit.Labels.wrapDiff] at *
      split_ifs at * <;> omega

/-- A raw Manhattan insertion replaces the value for that key. -/
def put {Ω : Type*} (m : ℤ → Option Ω) (id : ℤ) (v : Ω) (q : ℤ) :=
  if id = q then some v else m q

theorem last_duplicate (Ω : Type*) (m : ℤ → Option Ω) (k q : ℤ) (a b : Ω) :
    put (put m k a) k b q = put m k b q := by
      simp only [XAlgoAudit.Labels.put]
      split_ifs <;> grind

theorem distinct_updates (Ω : Type*) (m : ℤ → Option Ω) (k j q : ℤ) (a b : Ω) (h : k ≠ j) :
    put (put m k a) j b q = put (put m j b) k a q := by
      simp only [XAlgoAudit.Labels.put]
      split_ifs <;> grind

/-- Membership view of the four cache words and of the 64 query positions. -/
def fits (k : ℤ) : Prop := 0 ≤ k ∧ k < 256
def bit (active : ℤ → Prop) (k : ℤ) : Prop := fits k ∧ active k
def covered (active : ℤ → Prop) : Prop := ∀ k, active k → fits k

def fastEligible (active query : ℤ → Prop) : Prop := covered active ∨ covered query

def answerBit (active query : ℤ → Prop) (k : ℤ) : Prop :=
  query k ∧ ((fastEligible active query ∧ bit active k) ∨
    (¬ fastEligible active query ∧ active k))

theorem absent_iff_coverage (active : ℤ → Prop) :
    (∀ k, ¬ bit active k → ¬ active k) ↔ covered active := by
      constructor
      · intro h
        grind [XAlgoAudit.Labels.covered, XAlgoAudit.Labels.bit]
      · intro h k h1 h2
        grind [XAlgoAudit.Labels.covered, XAlgoAudit.Labels.bit]

theorem fast_sound (active query : ℤ → Prop) (k : ℤ)
    (h : fastEligible active query) (q : query k) : bit active k ↔ active k := by
      constructor
      · intro h1
        (unfold XAlgoAudit.Labels.answerBit XAlgoAudit.Labels.fastEligible XAlgoAudit.Labels.covered XAlgoAudit.Labels.bit at *; grind)
      · intro h1
        (unfold XAlgoAudit.Labels.answerBit XAlgoAudit.Labels.fastEligible XAlgoAudit.Labels.covered XAlgoAudit.Labels.bit at *; grind)

theorem presence_exact (active query : ℤ → Prop) (k : ℤ) :
    answerBit active query k ↔ query k ∧ active k := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · (unfold XAlgoAudit.Labels.answerBit XAlgoAudit.Labels.fastEligible XAlgoAudit.Labels.covered XAlgoAudit.Labels.bit at *; grind)
        · (unfold XAlgoAudit.Labels.answerBit XAlgoAudit.Labels.fastEligible XAlgoAudit.Labels.covered XAlgoAudit.Labels.bit at *; grind)
      · intro h
        obtain ⟨ha, hb⟩ := h
        (unfold XAlgoAudit.Labels.answerBit XAlgoAudit.Labels.fastEligible XAlgoAudit.Labels.covered XAlgoAudit.Labels.bit at *; grind)

theorem overflow_fallback (active query : ℤ → Prop) (k : ℤ) (a : active k) (q : query k)
    (h : ¬ fits k) : ¬ fastEligible active query ∧ answerBit active query k := by
      refine ⟨?_, ?_⟩
      · intro h1
        grind [XAlgoAudit.Labels.covered, XAlgoAudit.Labels.fastEligible]
      · grind [XAlgoAudit.Labels.presence_exact]

theorem word_bounds (n : ℕ) (h : n < 256) :
    n / 64 < 4 ∧ n % 64 < 64 ∧ 64 * (n / 64) + n % 64 = n := by
      refine ⟨?_, ?_⟩
      · omega
      · refine ⟨?_, ?_⟩
        · omega
        · omega

theorem word_uniqueness (a b : ℕ) (w : a / 64 = b / 64) (i : a % 64 = b % 64) :
    a = b := by omega

def position (active : ℤ → Prop) (schema : List ℤ) (i : ℕ) : Prop :=
  i < 64 ∧ ∃ k, schema[i]? = some k ∧ active k

theorem position_complete (active : ℤ → Prop) (schema : List ℤ) (i : ℕ) (k : ℤ)
    (h : i < 64) (q : schema[i]? = some k) :
    position active schema i ↔ active k := by
      constructor
      · intro h1
        induction schema generalizing i <;> simp_all [XAlgoAudit.Labels.position]
      · intro h1
        induction schema generalizing i <;> simp_all [XAlgoAudit.Labels.position]

theorem duplicate_positions (active : ℤ → Prop) (k : ℤ) (xs : List ℤ) :
    position active (k :: k :: xs) 0 ↔ position active (k :: k :: xs) 1 := by
      constructor
      · intro h
        simp_all [XAlgoAudit.Labels.position]
      · intro h
        simp_all [XAlgoAudit.Labels.position]

/-- One resident invalidation record, with retention and guard enabled. -/
def record (held incoming : ℕ) := if held ≥ incoming then held else incoming

def skipBackfill (read inv now window : ℕ) : Prop :=
  0 < window ∧ read < inv ∧ now - inv ≤ window

def cooldown (read inv window ttl : ℕ) : Prop :=
  0 < window ∧ 0 < ttl ∧ inv ≤ read ∧ read - inv ≤ window

def hit (stamp now ttl : ℕ) : Prop := now - stamp < ttl

def heal (expected current : ℕ) : Option ℕ :=
  if current = expected then none else some current

theorem record_max (x y : ℕ) : record x y = max x y := by
  rw [max_comm, max_def]
  simp [record]

theorem out_of_order (t a b : ℕ) : record (record t a) b = record (record t b) a := by grind [XAlgoAudit.Labels.record]

theorem no_regression (t a b : ℕ) :
    t ≤ record (record t a) b ∧ a ≤ record (record t a) b ∧ b ≤ record (record t a) b := by
      refine ⟨?_, ?_⟩
      · grind [XAlgoAudit.Labels.record]
      · refine ⟨?_, ?_⟩
        · grind [XAlgoAudit.Labels.record]
        · grind [XAlgoAudit.Labels.record]

theorem replay_idempotent (t a : ℕ) : record (record t a) a = record t a := by grind [XAlgoAudit.Labels.record]

theorem guarded_window (r i n w : ℕ) (hw : 0 < w) (hr : r < i) :
    skipBackfill r i n w ↔ n ≤ i + w := by
      constructor
      · intro h
        fun_induction Nat.add i w <;> simp_all [XAlgoAudit.Labels.skipBackfill]
        rename_i x b h1
        omega
      · intro h
        fun_induction Nat.add i w <;> simp_all [XAlgoAudit.Labels.skipBackfill]
        rename_i x b h1
        omega

theorem disjoint_guards (r i n w c t : ℕ) (h : skipBackfill r i n w) :
    ¬ cooldown r i c t := by
      intro h1
      (
        have h_1 := h.left
        have h_2 := h.right.left
        have h_3 := h.right.right
        have h1_4 := h1.left
        have h1_5 := h1.right.left
        have h1_6 := h1.right.right.left
        have h1_7 := h1.right.right.right
      )
      omega

theorem equal_read_boundary (i n w c t : ℕ) (hc : 0 < c) (ht : 0 < t) :
    ¬ skipBackfill i i n w ∧ cooldown i i c t := by
      refine ⟨?_, ?_⟩
      · intro h
        simp_all [XAlgoAudit.Labels.skipBackfill]
      · simp_all [XAlgoAudit.Labels.cooldown]

theorem strict_ttl (s n ttl : ℕ) (h : s ≤ n) :
    hit s n ttl ↔ n < s + ttl := by
      constructor
      · intro h1
        fun_induction Nat.add s ttl <;> simp_all [XAlgoAudit.Labels.hit]
        rename_i x b h2
        omega
      · intro h1
        unfold XAlgoAudit.Labels.hit at *
        omega

theorem ttl_cap (s n ttl cap : ℕ) :
    hit s n (min ttl cap) ↔ hit s n ttl ∧ hit s n cap := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · simp_all [XAlgoAudit.Labels.hit]
        · simp_all [XAlgoAudit.Labels.hit]
      · intro h
        obtain ⟨ha, hb⟩ := h
        simp_all [XAlgoAudit.Labels.hit]

theorem heal_preserves_replacement (old current : ℕ) (h : old < current) :
    heal old current = some current := by grind [XAlgoAudit.Labels.heal]

/-- Ledger probe on a snapshot. None denotes suspension, some name denotes a label. -/
structure Hold where
  user : ℤ
  cleared : Bool
  expires : ℤ
  label : Option ℕ

def visibleHold (users : List ℤ) (labels : List ℕ) (now : ℤ) (row : Hold) : Prop :=
  row.user ∈ users ∧ row.cleared = false ∧ now < row.expires ∧
    (row.label = none ∨ ∃ l, row.label = some l ∧ l ∈ labels)

theorem duplicate_probe (u : ℤ) (us : List ℤ) (ls : List ℕ) (n : ℤ) (r : Hold) :
    visibleHold (u :: u :: us) ls n r ↔ visibleHold (u :: us) ls n r := by
      constructor
      · intro h
        (cases r; simp only [XAlgoAudit.Labels.visibleHold] at *; grind)
      · intro h
        (cases r; simp only [XAlgoAudit.Labels.visibleHold] at *; grind)

theorem hold_decay (us : List ℤ) (ls : List ℕ) (n m : ℤ) (r : Hold)
    (h : n ≤ m) (hm : visibleHold us ls m r) : visibleHold us ls n r := by
      (
        have hm_1 := hm.left
        have hm_2 := hm.right.right.right
        have hm_3 := hm.right.left
        have hm_4 := hm.right.right.left
      )
      cases r
      simp only [XAlgoAudit.Labels.visibleHold] at *
      grind

theorem expired_hold (us : List ℤ) (ls : List ℕ) (r : Hold) :
    ¬ visibleHold us ls r.expires r := by
      intro h
      (
        have h_1 := h.left
        have h_2 := h.right.left
        have h_3 := h.right.right.left
        have h_4 := h.right.right.right
      )
      omega

def ledgerBudget (deadline statement : ℕ) :=
  if deadline < statement then deadline else statement + 100

theorem ledger_slack (d s : ℕ) :
    d < ledgerBudget d s ↔ s ≤ d ∧ d < s + 100 := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · grind [XAlgoAudit.Labels.ledgerBudget]
        · grind [XAlgoAudit.Labels.ledgerBudget]
      · intro h
        obtain ⟨ha, hb⟩ := h
        grind [XAlgoAudit.Labels.ledgerBudget]

theorem equality_budget (s : ℕ) :
    ledgerBudget s s = s + 100 ∧ ledgerBudget (s + 100) s = s + 100 := by
      refine ⟨?_, ?_⟩
      · simp_all [XAlgoAudit.Labels.ledgerBudget]
      · simp_all [XAlgoAudit.Labels.ledgerBudget]

/-- Aggregation checks the count after the media window and selector are applied. -/
def matchesCount (window minimum matching : ℕ) : Prop :=
  0 < window ∧ 0 < minimum ∧ minimum ≤ matching

theorem threshold_monotone (w m a b : ℕ) (h : matchesCount w m a) (hab : a ≤ b) :
    matchesCount w m b := by
      simp only [XAlgoAudit.Labels.matchesCount] at *
      omega

theorem impossible_threshold (w m a : ℕ) (h : a ≤ w) (hm : w < m) :
    ¬ matchesCount w m a := by
      intro h1
      (
        have h1_1 := h1.left
        have h1_2 := h1.right.left
        have h1_3 := h1.right.right
      )
      omega

/-- Compose the timestamp conversion with framing. The payload is the
already serialized map, and minimum is its cached expiry summary. -/
structure Envelope where
  minimum : Option ℤ
  payload : Bytes
  deriving DecidableEq

def serialize (r : Envelope) : Bytes :=
  match r.minimum with
  | none => encode (.plain r.payload)
  | some t => encode (.timed (little (bits t)) r.payload)

def project : Record → Envelope
  | .plain xs => ⟨none, xs⟩
  | .timed w xs => ⟨some (signed (unsigned w)),xs⟩

def deserialize (xs : Bytes) := (decode xs).map project

def valid (r : Envelope) : Prop :=
  ∀ t, r.minimum = some t → -9223372036854775808 ≤ t ∧ t < 9223372036854775808

theorem timed_roundtrip (t : ℤ) (xs : Bytes) (lo : -9223372036854775808 ≤ t)
    (hi : t < 9223372036854775808) :
    deserialize (serialize ⟨some t,xs⟩) = some ⟨some t,xs⟩ := by simp [XAlgoAudit.Labels.deserialize, XAlgoAudit.Labels.serialize, XAlgoAudit.Labels.decode_encode, XAlgoAudit.Labels.project, XAlgoAudit.Labels.timestamp_roundtrip, *]

theorem envelope_roundtrip (r : Envelope) (h : valid r) :
    deserialize (serialize r) = some r := by
      (
        have h_1 := by unfold XAlgoAudit.Labels.valid at h; exact h
        have h_2 := fun t a => (h t a).left
        have h_3 := fun t a => (h t a).right
      )
      rcases r with ⟨_ | t, xs⟩ <;> simp [XAlgoAudit.Labels.valid] at * <;> first | rfl | grind [XAlgoAudit.Labels.timed_roundtrip]

theorem unique_envelope (a b : Envelope) (ha : valid a) (hb : valid b)
    (h : serialize a = serialize b) : a = b := by grind [XAlgoAudit.Labels.envelope_roundtrip]

theorem field_suffix_unique (n : ℤ) (xs a b c d : Bytes)
    (h : readField n xs = some (a,b)) (k : readField n xs = some (c,d)) :
    a = c ∧ b = d := by
      refine ⟨?_, ?_⟩
      · grind
      · grind

/-- Country lists collapse absent and explicitly empty values on the protobuf path. -/
def countries {Ω : Type*} (input : Option (List Ω)) : Option (List Ω) :=
  match input.getD [] with
  | [] => none
  | a :: xs => some (a :: xs)

theorem country_normalization (Ω : Type*) (x : Ω) (xs : List Ω) :
    countries (some ([] : List Ω)) = countries none ∧
    countries (some (x :: xs)) = some (x :: xs) := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

/-- A failed position has no readable mask. On success a zero mask is a value. -/
def readMask (failed : Bool) (mask : ℕ) : Option ℕ :=
  if failed then none else some mask

theorem zero_is_data (failed : Bool) (mask : ℕ) :
    readMask failed mask = some 0 ↔ failed = false ∧ mask = 0 := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · cases failed <;> simp_all [XAlgoAudit.Labels.readMask]
        · cases failed <;> simp_all [XAlgoAudit.Labels.readMask]
      · intro h
        obtain ⟨ha, hb⟩ := h
        subst ha
        subst hb
        rfl

/-- Among matching holds, max_by_key keeps the last maximum. -/
def longest (a b : Hold) : Hold := if a.expires > b.expires then a else b

theorem longest_expiry (a b : Hold) :
    (longest a b).expires = max a.expires b.expires := by
      unfold XAlgoAudit.Labels.longest at *
      split_ifs at * <;> omega

theorem enforcement_recheck (a b : Hold) (n : ℤ) :
    n < (longest a b).expires ↔ n < a.expires ∨ n < b.expires := by
      constructor
      · intro h
        (unfold XAlgoAudit.Labels.longest at *; split_ifs at * <;> omega)
      · intro h
        (unfold XAlgoAudit.Labels.longest at *; split_ifs at * <;> omega)

end XAlgoAudit.Labels
