module

public import ConductorDescent.SmallNorm.FibreBlocks

/-!
# Complementary residues

For a single coset difference use the counts in the three
directions. Subtracting either of the last two from the first
removes complete triangles. Centring the result at two turns
the condition on the two rows into complementation of digits.
For products in the same coset add one mark on each row.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

/-- Three multiplicities for each nonidentity lag. -/
abbrev Counts := ℕ → Fin 9 → ℕ

/-- Packed columns represent all three multiplicities. -/
structure Reads (c : Counts) (f : ℕ → ℕ) : Prop where
  represents : ∀ j, j < 3 → f j = number 512 (c j)
  bound : ∀ j, j < 3 → ∀ r, c j r ≤ 10

/-- The complementary-residue condition, with the stated number of marks per row. -/
@[expose]
def Balanced (m : ℕ) (a b : Counts) : Prop :=
  ∀ j, 1 ≤ j → j < 3 → ∀ r,
    (2 * m + a 0 r + b 0 r) % 5 = (a j r + b j r) % 5

/-- Reduce the differences from column zero, with a bias to keep digits nonnegative. -/
@[expose]
def column (m x y : ℕ) : ℕ :=
  dsimp% only [NatOps.add, NatOps.sub, NatOps.mul]
    reduce9 ((12 + m) * units9 + x - y)

/-- The key in the identity coset needs only the first comparison. -/
@[expose]
def principal (f : ℕ → ℕ) : ℕ := column 1 (f 0) (f 1)

/-- At the other cosets use both comparisons. -/
@[expose]
def cross (f : ℕ → ℕ) : ℕ :=
  dsimp% only [NatOps.add, NatOps.shl]
    column 0 (f 0) (f 1) + (column 0 (f 0) (f 2) <<< 81)

/-- Largest possible key in one comparison. -/
@[expose]
def top : ℕ := 4 * units9

/-- Largest key with two comparisons. -/
@[expose]
def both : ℕ := top + (top <<< 81)

variable {f g : ℕ → ℕ} {a b : Counts} {m j : ℕ}

private theorem value (h : Reads a f) (hm : m ≤ 1) (hj : j < 3) :
    column m (f 0) (f j) =
      number 512 (fun r => (12 + m + a 0 r - a j r) % 5) := by
  have diff (r : Fin 9) : a j r ≤ 12 + m + a 0 r := by
    have := h.bound j hj r
    omega
  simp only [column, ← NatOps.add, ← NatOps.mul, ← NatOps.sub]
  rw [units9_eq, number_mul, h.represents 0 (by decide), h.represents _ hj,
    number_add, number_sub _ (fun r => by simpa using diff r)]
  simp only [mul_one]
  exact reduce9_eq (fun r => by have := h.bound 0 (by decide) r; omega)

private theorem opposite (u : Reads a f) (v : Reads b g) (hm : m ≤ 1)
    (h : Balanced m a b) (hp : 1 ≤ j) (hj : j < 3) :
    column m (f 0) (f j) + column m (g 0) (g j) = top := by
  rw [value u hm hj, value v hm hj, number_add, top, units9_eq, number_mul]
  apply congrArg (number 512)
  funext r
  have := h j hp hj r
  have := u.bound j hj r
  have := v.bound j hj r
  omega

theorem principal_add (u : Reads a f) (v : Reads b g) (h : Balanced 1 a b) :
    principal f + principal g = top :=
  opposite u v (by decide) h (by decide) (by decide)

theorem both_add {x y z w : ℕ} (h : x + z = top) (k : y + w = top) :
    (x + (y <<< 81)) + (z + (w <<< 81)) = both := by
  rw [add_add_add_comm, h, both]
  simp only [Nat.shiftLeft_eq, ← add_mul, k]

theorem cross_add (u : Reads a f) (v : Reads b g) (h : Balanced 0 a b) :
    cross f + cross g = both :=
  both_add (opposite u v (by decide) h (by decide : 1 ≤ 1) (by decide))
    (opposite u v (by decide) h (by decide : 1 ≤ 2) (by decide))

/-- Four possible loops contribute at the identity coset. -/
@[expose]
def loops (p j : ℕ) : ℕ :=
  dsimp% only [NatOps.add]
    block p j + block p (15 + j) + block p (30 + j) + block p (45 + j)

/-- Four source positions each give either a target and a phase or the code twelve. -/
@[expose]
def slot (l i : ℕ) : ℕ :=
  dsimp% only [NatOps.div, NatOps.pow, NatOps.mod] l / 13 ^ i % 13

/-- A source with target at most three contributes one rotated block. -/
@[expose]
def part (p l i j : ℕ) : ℕ :=
  dsimp% only [NatOps.add, NatOps.div, NatOps.mod]
    NatOps.atIndex (fun v =>
      bif Nat.ble v 11 then block p (address i (v / 3) ((v + j) % 3)) else 0) (slot l i)

theorem part_def (p l i j : ℕ) :
    part p l i j =
      let v := slot l i
      if v < 12 then block p (address i (v / 3) ((v + j) % 3)) else 0 := by
  simp only [part, NatOps.atIndex_eq, Bool.cond_eq_ite, Nat.ble_eq, ← Nat.lt_succ_iff]
  rfl

/-- The four contributions to a coefficient. -/
@[expose]
def gather (p l j : ℕ) : ℕ :=
  dsimp% only [NatOps.add]
    part p l 0 j + part p l 1 j + part p l 2 j + part p l 3 j

end ConductorDescent.SmallNorm.Time.Ten.Fibre
