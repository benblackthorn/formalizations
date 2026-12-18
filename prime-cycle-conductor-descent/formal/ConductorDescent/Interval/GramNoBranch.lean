module

public import ConductorDescent.Interval.GramBranchBound
public import ConductorDescent.Interval.GramTotals
import Mathlib.Data.ZMod.Basic

/-!
# Excluding the branch case by divisibility

The total coefficient vector modulo the common row sum is
harmonic on the simple-root diagram. A branch would allow
a positive annihilator strictly below that modulus, conflicting
with the primitivity of the total.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I]

namespace Data

variable {A : Data I} {u : V I} {S : Finset (V I)}

private theorem total_harmonic (s : A.Simple u S) {c : I → V I → ℤ}
    (rep : ∀ i, A.B (combine S (c i)) = A.B (atom i)) :
    A.Harmonic S (fun x => (total c x : ZMod A.R)) := by
  intro x hx
  have eq := A.transfer (sum_atoms rep) x
  rw [s.local_formula hx (Subset.refl _) (total c), ite_eq_left hx, A.weight] at eq
  have div : (A.R : ℤ) ∣ 2 * total c x - ∑ y ∈ A.nbr S x, total c y := by
    rw [eq]
    exact dvd_mul_left _ _
  have vanish := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr div
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, sub_eq_zero] using vanish

/-- In the connected system of simple roots every degree is at most two. -/
theorem Simple.no_branch [Nonempty I] (s : A.Simple u S) (x : V I) (hx : x ∈ S) :
    (A.nbr S x).card ≤ 2 := by
  by_contra! bad
  have deg : (A.nbr S x).card = 3 := by have := s.degree_le hx; omega
  obtain ⟨c, rep⟩ := A.coefficients s.1.2
  obtain ⟨d, pos, high, each⟩ := s.annihilator (total_harmonic s rep) hx deg
  have div : (A.R : ℤ) ∣ d := by
    apply divides rep
    intro y hy
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul]
    exact each y hy
  have le := Int.le_of_dvd pos div
  have big := A.high
  omega

end Data

end ConductorDescent.Interval.Gram
