module

public import ConductorDescent.Interval.Placements
public import ConductorDescent.Interval.MixedPair
public import ConductorDescent.Interval.TernaryTable

/-!
# The eight mixed pairs over a fixed ternary pair

Index the two rows by a Boolean and use four successive powers of two.
For each choice put the adjoint in the unique position projecting to
the repeated ternary word. The table records those eight rows. Each
table entry is checked against the printed exponents.
-/

public section

namespace ConductorDescent.Interval.Mixed

/-- A row of exponents modulo fifteen. -/
abbrev Word := Fin 8 → Fin 15

/-- The eight lifts of one fixed ternary row. The other row of the pair
uses the opposite Boolean and the same power index. -/
@[expose]
def code (b : Bool) (j : Fin 4) : Word :=
  if b then
    ![![3, 2, 5, 7, 12, 13, 10, 8], ![9, 11, 5, 1, 6, 4, 10, 14],
      ![12, 8, 5, 13, 3, 7, 10, 2], ![6, 14, 5, 4, 9, 1, 10, 11]] j
  else
    ![![6, 11, 5, 1, 9, 4, 10, 14], ![3, 8, 5, 13, 12, 7, 10, 2],
      ![9, 14, 5, 4, 6, 1, 10, 11], ![12, 2, 5, 7, 3, 13, 10, 8]] j

/-- The translation after taking the adjoint of a powered printed row. -/
@[expose]
def origin (b : Bool) (j : Fin 4) : Fin 8 :=
  (if b then 3 else 1) + (if j.val % 2 = 0 then 0 else 4)

/-- Placements in exponent notation. -/
@[expose]
def recode (i : Placement) (W : Word) : Word := fun x =>
  if i.1 then -W (-(x + i.2)) else W (x + i.2)

/-- Check the link to the two printed rows before the choice of origin. -/
theorem code_origin : ∀ (b : Bool) (j : Fin 4) (x : Fin 8),
    ((code b j x).val + (if b then Eight.right else Eight.left) (-(x + origin b j)) *
      2 ^ j.val) % 15 = 0 := by decide +kernel

/-- Projection gives the same ternary word in all eight cases. -/
theorem code_projection : ∀ (b : Bool) (j : Fin 4) (x : Fin 8),
    ((code b j x).val * 10) % 15 = 5 * (Ternary.repeated x).val := by decide +kernel

/-- The first two entries distinguish the eight rows. -/
theorem code_unique : ∀ (a b : Bool) (i j : Fin 4),
    code a i 0 = code b j 0 → code a i 1 = code b j 1 → a = b ∧ i = j := by decide +kernel

/-- Every difference occurs in each row. -/
theorem code_differences : ∀ (b : Bool) (j : Fin 4) (z : Fin 15),
    ∃ x y : Fin 8, code b j x = z + code b j y := by decide +kernel

/-- A common unit power advances both power indices together. -/
theorem code_powers : ∀ m : Fin 15, m.val.Coprime 15 →
    ∃ d : Fin 4, ∃ i : Placement, ∀ (b : Bool) (j : Fin 4) (x : Fin 8),
      code b j x * m = recode i (code b (j + d)) x := by decide +kernel

/-- Every possible time multiplier acts through a common change of
power index and a placement on the two rows. -/
theorem code_time : ∀ m : Fin 8, (∃ y : Fin 8, y * m = 1) →
    ∃ d : Fin 4, ∃ i : Placement, ∀ (b : Bool) (j : Fin 4) (x : Fin 8),
      code b j (x * m) = recode i (code b (j + d)) x := by decide +kernel

end ConductorDescent.Interval.Mixed
