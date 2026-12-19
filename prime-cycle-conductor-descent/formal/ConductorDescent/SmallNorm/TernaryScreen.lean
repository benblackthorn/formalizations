module

public import ConductorDescent.Support.NatOps
public import ConductorDescent.SmallNorm.TernaryMeasurements

/-!
# Separating complementary readings

At each comparison, a common key designates one of the two
orientations or asks for another comparison. If both readings
are admitted, the last comparison has to admit both orientations.
This implication is independent of how the tables are made.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary

universe u

/-- A lookup uses three positions, one in each packed row. -/
structure Bucket where
  /-- Multiplier of the key before reduction modulo 2⁵²¹ − 1. -/
  salt : ℕ
  /-- Number of fields in each row and radix for the three indices. -/
  size : ℕ
  /-- Packed row indexed by the first digit from the right of the reduced key. -/
  a : ℕ
  /-- Packed row indexed by the second digit from the right of the reduced key. -/
  b : ℕ
  /-- Packed row indexed by the third digit from the right of the reduced key. -/
  c : ℕ

/-- Combine three fields by exclusive or and keep the prescribed number of low bits. -/
@[expose]
def Bucket.read (t : Bucket) (bits key : ℕ) :=
  dsimp% only [NatOps.mul, NatOps.mod, NatOps.sub, NatOps.pow, NatOps.div, NatOps.shr, NatOps.bxor]
    let q := (t.salt * key) % (2 ^ 521 - 1)
    let x := t.a >>> (bits * (q % t.size))
    let y := t.b >>> (bits * (q / t.size % t.size))
    let z := t.c >>> (bits * (q / (t.size * t.size) % t.size))
    (x ^^^ y ^^^ z) % (2 ^ bits)

/-- Each key selects one block of three rows. -/
structure Gate where
  /-- Select the three-row block used for a given key. -/
  pick : ℕ → Bucket

/-- Select a block and combine its three fields at this key. -/
@[expose]
def Gate.read (t : Gate) (bits key : ℕ) := (t.pick key).read bits key

/-- Use the smaller key and the common offset to select an orientation or continue. -/
@[expose]
def Gate.test (t : Gate) (l r base : ℕ) (further : Bool) : Bool :=
  let v := t.read 2 (min l r + base)
  if v = 2 then further else if v = 0 then l < r else r < l

theorem Gate.pair {t : Gate} {l r base : ℕ} {p q : Bool}
    (a : t.test l r base p = true) (b : t.test r l base q = true) : p = true ∧ q = true := by
  simp only [test] at a b
  rw [min_comm r l] at b
  split_ifs at a b
  · exact ⟨a, b⟩
  · exact (Nat.lt_asymm (of_decide_eq_true a) (of_decide_eq_true b)).elim
  exact (Nat.lt_asymm (of_decide_eq_true a) (of_decide_eq_true b)).elim

theorem Gate.take {t : Gate} {l r base k : ℕ} {xs : List ℕ} {p : ℕ → Bool}
    (mem : k ∈ xs) (h : t.test l r base (xs.all p) = true) : t.test l r base (p k) = true := by
  simp only [test] at h ⊢
  split_ifs at h ⊢
  · exact List.all_eq_true.mp h k mem
  all_goals exact h

/-- A template, its fifth-root assignment and the unanchored occurrences. -/
structure Item where
  /-- Index of the template supplying the eleven occurrences. -/
  n : ℕ
  /-- Setting that specifies the fifth-root assignment for this template. -/
  k : ℕ
  /-- Template occurrence at time 2, position 2 in the zero-based reading order. -/
  a : ℕ
  /-- Template occurrence at time 10, position 3 in the zero-based reading order. -/
  b : ℕ
  /-- Template occurrence at time 3, position 4 in the zero-based reading order. -/
  c : ℕ
  /-- Template occurrence at time 9, position 5 in the zero-based reading order. -/
  d : ℕ
  /-- Template occurrence at time 4, position 6 in the zero-based reading order. -/
  e : ℕ
  /-- Template occurrence at time 8, position 7 in the zero-based reading order. -/
  f : ℕ
  /-- Template occurrence at time 5, position 8 in the zero-based reading order. -/
  g : ℕ
  /-- Template occurrence at time 7, position 9 in the zero-based reading order. -/
  h : ℕ
  /-- Template occurrence at time 6, position 10 in the zero-based reading order. -/
  i : ℕ

/-- Three successive comparisons and a final test on the complete reading. -/
structure Screen where
  /-- Compare the constant character invariant with its negative. -/
  first : Gate
  /-- Include the squared quadratic character invariant in the common key. -/
  second : Gate
  /-- Include the sum of the invariants for the four individual directions. -/
  third : Gate
  /-- Test a reading when all three comparisons permit both orientations. -/
  retain : Item → Bool

/-- Representative of the additive inverse of a reduced value modulo 2¹⁴⁰ − 1. -/
@[expose]
def oppositeVal (x : ℕ) := (modulus - x) % modulus

/-- Test the second and third comparisons, continuing to the final test if needed. -/
@[expose]
def Screen.later (s : Screen) (x y z : ℕ) (p : Bool) :=
  s.second.test x (oppositeVal x) (modulus * y)
    (s.third.test (x * modulus + z) (oppositeVal x * modulus + oppositeVal z) (modulus ^ 2 * y) p)

/-- Test an occurrence order, considering every required fifth-root setting. -/
@[expose]
def Screen.check (s : Screen) (n : ℕ) : Check := fun a b c d e f g h i =>
  let o := observe n a b c d e f g h i
  let x := primary o
  s.first.test x (oppositeVal x) 0 ((settings n).all fun k =>
    s.later x (secondary o k) (tertiary o k) (s.retain ⟨n, k, a, b, c, d, e, f, g, h, i⟩))

/-- Apply the three comparisons to a stamp with a supplied final test. -/
def Screen.pass (s : Screen) (v : Stamp) (p : Bool) :=
  s.first.test v.initial.val (oppositeVal v.initial.val) 0
    (s.later v.initial.val v.middle.val v.last.val p)

private theorem opposite_val_eq {x y : Residue} (h : x + y = 0) :
    oppositeVal x.val = y.val := by
  have e : y = -x := eq_neg_of_add_eq_zero_right h
  rw [e, oppositeVal, ZMod.neg_val']

theorem Screen.pair {s : Screen} {u v : Stamp} {p q : Bool}
    (o : Opposite u v) (a : s.pass u p = true) (b : s.pass v q = true) :
    p = true ∧ q = true := by
  have ha := opposite_val_eq o.1
  have hb := opposite_val_eq ((add_comm _ _).trans o.1)
  have hc := opposite_val_eq o.2.2
  have hd := opposite_val_eq ((add_comm _ _).trans o.2.2)
  simp only [pass, later, ha, hb, hc, hd, o.2.1] at a b
  obtain ⟨a', b'⟩ := Gate.pair a b
  obtain ⟨a'', b''⟩ := Gate.pair a' b'
  exact Gate.pair a'' b''

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {r : ℕ}

/-- The template, setting and nine unanchored occurrence indices of a candidate. -/
@[expose]
def Candidate.item (c : Candidate A) : Item :=
  ⟨c.n, c.ticket, (c.p 2).val, (c.p 3).val, (c.p 4).val, (c.p 5).val,
    (c.p 6).val, (c.p 7).val, (c.p 8).val, (c.p 9).val, (c.p 10).val⟩

/-- The traversal passes the comparison tests on each of the sixty templates. -/
@[expose]
def Screen.Verified (s : Screen) :=
  ∀ n, n < 60 → run n (s.check n) (initials n) = true

theorem Candidate.pass (c : Candidate A) (s : Screen) (ok : s.Verified)
    (hr : r ≠ 0) (row : IsRow r A) :
    s.pass (stamp A c.e c.z c.w) (s.retain c.item) = true := by
  have h := c.checked _ (ok c.n c.small)
  obtain ⟨a, b, d⟩ := c.reads hr row
  rw [Screen.pass, ← a, ← b, ← d]
  exact Gate.take c.listed h

theorem Screen.retain_pair {s : Screen} (ok : s.Verified) (u : Uniform A B)
    (c : Candidate A) (d : Candidate B) (hr : r ≠ 0) (a : IsRow r A) (b : IsRow r B) :
    s.retain c.item = true ∧ s.retain d.item = true :=
  Screen.pair (stamp_opposite u c.clock d.clock c.fifth c.third d.fifth d.third)
    (c.pass s ok hr a) (d.pass s ok hr b)

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
