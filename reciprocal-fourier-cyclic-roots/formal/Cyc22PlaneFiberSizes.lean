module

public import Cyc22PlaneLetters
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-! Separate the three border contributions on the two actual and abstract alphabets. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- One contribution to a point's labelled multiplicity. -/
@[expose] def hit (e p : Point) : ℕ := if p = e then 1 else 0

theorem hit_sum {ι : Type} (s : Finset ι) (v : ι → Point) (e : Point) :
    mass s v e = ∑ x ∈ s, hit e (v x) := by
  simp only [mass, hit, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

theorem outside_zero {ι : Type} {s : Finset ι} {v : ι → Point}
    (h : ∀ i ∈ s, Cube (v i)) {e : Point} (he : ¬ Cube e) : mass s v e = 0 := by
  apply Finset.card_filter_eq_zero_iff.mpr
  intro i hi hv
  exact he (hv ▸ h i hi)

theorem actual_split {a b c : F} (h : Separated a b c) (e : Point) :
    mass Finset.univ (viewAt a b c) e =
    hit e (viewAt a b c a) + (hit e (viewAt a b c b) + hit e (viewAt a b c c)) +
      interior a b c e := by
  have ha : a ∉ ({b, c} : Keys) := by simp [h.1, h.2.1]
  have hb : b ∉ ({c} : Keys) := by simp [h.2.2]
  rw [hit_sum, ← Finset.sum_add_sum_compl ({a, b, c} : Keys),
    Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton, interior, hit_sum]

theorem abstract_split (f : Fin 3 → Point) (g : Fin 8 → Point) (e : Point) :
    mass Finset.univ (Sum.elim f g) e =
    hit e (f 0) + (hit e (f 1) + hit e (f 2)) + mass Finset.univ g e := by
  rw [hit_sum, Fintype.sum_sum_type, Fin.sum_univ_three, hit_sum]
  exact congrArg (fun n => n + ∑ i : Fin 8, hit e (g i))
    (Nat.add_assoc (hit e (f 0)) (hit e (f 1)) (hit e (f 2)))

theorem reflected_hit (e p : Point) : hit e (reflect p) = hit (reflect e) p := by
  have h : reflect p = e ↔ p = reflect e := by
    constructor
    · intro u
      rw [← u, reflect_twice]
    · intro u
      rw [u, reflect_twice]
  simp only [hit, h]

theorem reflected_mass {ι : Type} (s : Finset ι) (v : ι → Point) (e : Point) :
    mass s (fun i => reflect (v i)) e = mass s v (reflect e) := by
  rw [hit_sum, hit_sum]
  exact Finset.sum_congr rfl (fun _ _ => reflected_hit _ _)

theorem reflected_not_cube {e : Point} (h : ¬ Cube e) : ¬ Cube (reflect e) := by
  intro w
  exact h (by simpa only [reflect_twice] using reflect_cube w)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
