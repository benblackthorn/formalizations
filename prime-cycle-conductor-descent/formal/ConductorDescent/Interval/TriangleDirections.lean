module

public import ConductorDescent.Interval.TriangleChain
import ConductorDescent.Interval.Parameters

/-!
# The orders of the phase cubes

Let each triple of phase cubes start at one and be constant or injective
in an alphabet of odd order. Suppose each nonidentity ratio that occurs
has at least three directed edges across the two rows. If d occurs and
is not a cube root of unity, one row supplies it twice and the other
once or twice. The first row supplies its square exactly once,
so the second supplies the square twice and the fourth power once.
That fourth power must occur on the first row, forcing order five.
The two rows therefore have all phase cubes in a common subgroup of
order three or five.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary

variable {k : ℕ} {X Y : Fin 3 → ℂ} {d : ℂ}

/-- A constant list of ones or three distinct labels, starting at one. -/
@[expose]
def Labels (k : ℕ) (X : Fin 3 → ℂ) : Prop :=
  IsRow k X ∧ X 0 = 1 ∧ (X = 1 ∨ Function.Injective X)

theorem Rich.symm (h : Rich X Y) : Rich Y X := by
  intro d ne pos
  rw [add_comm] at pos ⊢
  exact h d ne pos

private theorem limit (ko : Odd k) (h : Labels k X)
    (hd : d ∈ roots k) (nc : d ^ 3 ≠ 1) : (edges X d).card ≤ 2 := by
  by_cases two : 2 ≤ (edges X d).card
  · exact (chain_counts ko hd nc (fun i => letter_ne_zero ko.pos.ne' (h.1 i)) h.2.2 two).1
  · omega

private theorem occurs (ko : Odd k) (h : Labels k X) (e : Rich X Y)
    (hd : d ∈ roots k) (nc : d ^ 3 ≠ 1) (pos : 0 < (edges X d).card) :
    0 < (edges Y d).card := by
  have total := e d (by rintro rfl; exact nc (one_pow _)) (by omega)
  have le := limit ko h hd nc
  omega

private theorem doubled (ko : Odd k) (h : Labels k X) (g : Labels k Y) (e : Rich X Y)
    (hd : d ∈ roots k) (nc : d ^ 3 ≠ 1) (two : 2 ≤ (edges X d).card) : d ^ 5 = 1 := by
  obtain ⟨_, one, done⟩ :=
    chain_counts ko hd nc (fun i => letter_ne_zero ko.pos.ne' (h.1 i)) h.2.2 two
  have n2 : (d ^ 2) ^ 3 ≠ 1 := by rw [pow_right_comm]; exact no_square ko (letter_pow hd) nc
  have n4 : (d ^ 4) ^ 3 ≠ 1 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, pow_right_comm]
    exact no_square ko (letter_pow (letter_pow hd)) n2
  have both := e (d ^ 2) (by intro eq; exact n2 (by rw [eq, one_pow])) (by omega)
  have ge : 2 ≤ (edges Y (d ^ 2)).card := by omega
  have next := (chain_counts ko (letter_pow hd) n2
    (fun i => letter_ne_zero ko.pos.ne' (g.1 i)) g.2.2 ge).2.1
  rw [← pow_mul] at next
  apply done
  exact occurs ko g e.symm (letter_pow hd) n4 (by rw [show 4 = 2 * 2 by rfl, next]; decide)

private theorem alternatives (ko : Odd k) (h : Labels k X) (g : Labels k Y) (e : Rich X Y)
    (i j : Fin 3) : (X i / X j) ^ 3 = 1 ∨ (X i / X j) ^ 5 = 1 := by
  let d := X i / X j
  by_cases nc : d ^ 3 = 1
  · exact .inl nc
  have hd : d ∈ roots k := root_div (h.1 i) (h.1 j)
  have pos : 0 < (edges X d).card := edge_pos X i j
  have ne : d ≠ 1 := by intro eq; exact nc (by rw [eq, one_pow])
  have total := e d ne (by omega)
  right
  change d ^ 5 = 1
  by_cases two : 2 ≤ (edges X d).card
  · exact doubled ko h g e hd nc two
  exact doubled ko g h e.symm hd nc (by omega)

private theorem fifth (ko : Odd k) (h : Labels k X) (g : Labels k Y) (e : Rich X Y)
    (nontrivial : ¬ IsRow 3 X) : IsRow 5 X := by
  have each (i : Fin 3) : X i ^ 3 = 1 ∨ X i ^ 5 = 1 := by
    simpa only [h.2.1, div_one] using alternatives ko h g e i 0
  change ¬ ∀ i, X i ^ 3 = 1 at nontrivial
  obtain ⟨i, hi⟩ := not_forall.mp nontrivial
  have five := (each i).resolve_left hi
  intro j
  change X j ^ 5 = 1
  rcases each j with hj | hj
  · rcases alternatives ko h g e i j with eq | eq
    · rw [div_pow, hj, div_one] at eq
      exact (hi eq).elim
    · rw [div_pow, five, one_div] at eq
      exact inv_eq_one.mp eq
  · exact hj

private theorem transfer (ko : Odd k) (h : Labels k X) (e : Rich X Y)
    (small : IsRow 3 Y) : IsRow 3 X := by
  intro i
  change X i ^ 3 = 1
  by_contra ne
  have pos := edge_pos X i 0
  rw [h.2.1, div_one] at pos
  obtain ⟨⟨u, v⟩, hit⟩ := Finset.card_pos.mp (occurs ko h e (h.1 i) ne pos)
  rw [edge_iff] at hit
  apply ne
  rw [← hit, div_pow, small, small, div_one]

/-- The common alphabet for the phase cubes is ternary or quinary. -/
theorem orders (ko : Odd k) (h : Labels k X) (g : Labels k Y) (e : Rich X Y) :
    (IsRow 3 X ∧ IsRow 3 Y) ∨ (IsRow 5 X ∧ IsRow 5 Y) := by
  by_cases sx : IsRow 3 X
  · exact .inl ⟨sx, transfer ko g e.symm sx⟩
  have sy := mt (transfer ko h e) sx
  exact .inr ⟨fifth ko h g e sx, fifth ko g h e.symm sy⟩

end ConductorDescent.Interval.Triangles
