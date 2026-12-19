module

public import ConductorDescent.SmallNorm.FibreKeys

/-!
# Separating the two sides of a complementary comparison

An index and its complement use the same table entry. A first
table either admits just one side or asks for an off-diagonal
comparison, designating the side on which coset zero must lead
to coset one. A second table separates the attainable comparison
values on those two sides. The tables need no injectivity property.
Long rows are written in blocks of 3,840 bits, least significant
first. Joining them once lets all lookups share the same row.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

/-- In a long row, each full block holds 3,840 bits. -/
@[expose]
def packedRow (width : ℕ) (blocks : List ℕ) (i : ℕ) : ℕ :=
  let row := blocks.foldr (fun b rest => Nat.add b (Nat.shiftLeft rest 3840)) 0
  Nat.land (Nat.shiftRight row (Nat.mul width i)) (Nat.sub (Nat.pow 2 width) 1)

/-- Three packed rows of residues and an index multiplier. -/
structure FilterTable where
  /-- Multiplier of the key before reduction modulo 2²⁵⁵ − 19. -/
  salt : ℕ
  /-- Number of fields in each row and radix for the three indices. -/
  size : ℕ
  /-- First row, indexed by the least significant digit of the reduced key. -/
  x : ℕ → ℕ
  /-- Second row, indexed by the second digit from the right of the reduced key. -/
  y : ℕ → ℕ
  /-- Third row, indexed by the third digit from the right of the reduced key. -/
  z : ℕ → ℕ

/-- The three fields are combined by exclusive or. -/
@[expose]
def FilterTable.read (f : FilterTable) (width v : ℕ) : ℕ :=
  dsimp% only [NatOps.sub, NatOps.mul, NatOps.div, NatOps.mod, NatOps.pow, NatOps.bxor]
    let q := (f.salt * v) % (2 ^ 255 - 19)
    let x := f.x (q % f.size)
    let y := f.y (q / f.size % f.size)
    let z := f.z (q / (f.size * f.size) % f.size)
    (x ^^^ y ^^^ z) % (2 ^ width)

/-- Tables for the within-coset and between-coset tests. -/
structure Filter where
  /-- Two-bit decision giving the allowed side or the side to anchor. -/
  initial : FilterTable
  /-- Orientation bit for a comparison between cosets. -/
  crossing : FilterTable

/-- Class of a pair of complementary indices. -/
@[expose]
def role (f : Filter) (k : ℕ) := f.initial.read 2 (NatOps.smaller k (top - k))

/-- The orientation of the key on this side. -/
@[expose]
def side (k : ℕ) := if k < top - k then 0 else 1

/-- The two sides must have different indices and the correct orientation. -/
@[expose]
def firstTest (f : Filter) (k : ℕ) : Bool :=
  k != top - k && (2 ≤ role f k || role f k == side k)

/-- When a comparison is required, one side has a prescribed first edge. -/
@[expose]
def marked (f : Filter) (k : ℕ) : Bool := role f k == 2 + side k

/-- The comparison is evaluated in the orientation of the lower key. -/
@[expose]
def nextTest (f : Filter) (k v : ℕ) : Bool :=
  let a := NatOps.smaller k (top - k)
  let b := if k < top - k then v else both - v
  (dsimp% only [NatOps.add, NatOps.shl] f.crossing.read 1 (a + (b <<< 81))) == side k

theorem first_pair {f : Filter} {k l : ℕ} (sum : k + l = top)
    (left : firstTest f k = true) (right : firstTest f l = true) :
    2 ≤ role f k ∧ 2 ≤ role f l ∧ marked f k ≠ marked f l := by
  have first : top - k = l := by omega
  have second : top - l = k := by omega
  have same : role f l = role f k := by
    rw [role, role, first, second, NatOps.smaller_eq, NatOps.smaller_eq, min_comm k l]
  have bound : role f k < 4 := Nat.mod_lt _ (by decide)
  simp only [firstTest, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, same, side, first, second] at left right
  simp only [marked, side, same, first, second]
  split_ifs <;> first | omega | grind

theorem next_pair {f : Filter} {k l u v : ℕ} (sum : k + l = top) (ne : k ≠ top - k)
    (score : u + v = both) (left : nextTest f k u = true) (right : nextTest f l v = true) :
    False := by
  have first : top - k = l := by omega
  have second : top - l = k := by omega
  have a : both - v = u := by omega
  have b : both - u = v := by omega
  simp only [nextTest, side, NatOps.smaller_eq, beq_iff_eq, first, second,
    min_comm l k, a, b] at left right
  rcases lt_or_gt_of_ne (show k ≠ l by omega) with h | h
  · rw [ite_eq_left h, ite_eq_left h] at left
    rw [ite_eq_right h.not_gt, ite_eq_right h.not_gt] at right
    exact zero_ne_one (left.symm.trans right)
  rw [ite_eq_left h, ite_eq_left h] at right
  rw [ite_eq_right h.not_gt, ite_eq_right h.not_gt] at left
  exact zero_ne_one (right.symm.trans left)

end ConductorDescent.SmallNorm.Time.Ten.Fibre
