module

public import ConductorDescent.Interval.TernaryTable

/-!
# Position codes for three triangles on eight sites

Fix one letter of the marked triangle at the origin. After the other
marked letter is placed there are six positions left. Name the triangle
occupying the first of these positions and use that position to fix its
phase. The other two entries take one of five and then one of four
positions. Only two orders remain on the last triangle once its phase
has been fixed. All positions refer to the array after the previous swap.
-/

public section

namespace ConductorDescent.Interval.Triangles

/-- The four position choices after translation. -/
abbrev Layout := Fin 7 × Fin 5 × Fin 4 × Fin 2

/-- The phase index and the ternary exponent within a phase. -/
abbrev Symbol := Fin 3 × Fin 3

/-- A sequence on the eight sites. -/
abbrev Code := Fin 8 → Symbol

/-- Position `n + j` of the entry to swap with the first unassigned entry. -/
@[expose]
def atOffset (n : ℕ) (j : Fin (8 - n)) : Fin 8 :=
  ⟨n + j.val, by omega⟩

/-- Restore the original order of the positions. -/
@[expose]
def arrange {α : Type} (i : Layout) (W : Fin 8 → α) : Fin 8 → α :=
  W ∘ Equiv.swap 6 (atOffset 6 i.2.2.2) ∘
    Equiv.swap 4 (atOffset 4 i.2.2.1) ∘
    Equiv.swap 3 (atOffset 3 i.2.1) ∘
    Equiv.swap 1 (atOffset 1 i.1)

/-- Shift the ternary exponent by a specified amount. -/
@[expose]
def rotate (a : Symbol) (d : Fin 3) : Symbol := (a.1, a.2 + d)

/-- The two marked letters followed by two full triangles, returned to
their original positions. -/
@[expose]
def code (i : Layout) (a b : Symbol) : Code :=
  arrange i ![(0, 1), (0, 2), a, rotate a 1, rotate a 2, b, rotate b 1, rotate b 2]

/-- A layout in which the three triangles have distinct phase classes. -/
@[expose]
def distinct (i : Layout) : Code := code i (1, 0) (2, 0)

/-- The weights for the comparison at the identity and away from it. -/
@[expose]
def weight (inside : Bool) : Fin 3 → Fin 3 → ℕ :=
  if inside then
    ![![9538, 1060, 1664], ![6597, 3615, 2050], ![7997, 3255, 1010]]
  else
    ![![575, 446, 21], ![41, 506, 495], ![614, 126, 302]]

/-- The weight of each complete triple is twice the modulus. -/
@[expose]
def modulus (inside : Bool) : ℕ := if inside then 6131 else 521

theorem weight_sum : ∀ inside t, weight inside t 0 + weight inside t 1 + weight inside t 2 =
    2 * modulus inside := by decide

/-- The three lags used by the tests. -/
@[expose]
def lag (t : Fin 3) : Fin 8 := ⟨t.val + 1, by omega⟩

/-- Evaluate a weight on the eight directed edges and one correction
at each of the three lags. -/
@[expose]
def statistic (f : Fin 3 → Symbol → Symbol → ℕ) (W : Code) : ℕ :=
  ∑ t, (f t (0, 0) (0, 0) + ∑ x, f t (W x) (W (x + lag t)))

/-- Weight only products in the cubic subgroup. -/
@[expose]
def internal (W : Code) : ℕ :=
  statistic (fun t a b => if a.1 = b.1 then weight true t (a.2 - b.2) else 0) W

/-- Weight one directed crossing, allowing an arbitrary ternary rotation. -/
@[expose]
def crossing (W : Code) (s u d : Fin 3) : ℕ :=
  statistic (fun t a b =>
    if a.1 = s ∧ b.1 = u then weight false t (a.2 - b.2 + d) else 0) W

/-- Weight products in the class of a chosen primitive ninth root. The
two unmarked phases are powers with exponents a and b of that root. -/
@[expose]
def ninth (W : Code) (a b : Fin 9) : ℕ :=
  let e := ![0, a, b]
  statistic (fun t x y =>
    let z := e x.1 - e y.1
    if z.val % 3 = 1 then
      weight false t (x.2 - y.2 + ⟨z.val / 3, by omega⟩)
    else 0) W

end ConductorDescent.Interval.Triangles
