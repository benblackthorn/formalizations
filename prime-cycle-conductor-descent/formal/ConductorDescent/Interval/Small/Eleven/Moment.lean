module

public import ConductorDescent.Interval.Small.Eleven.TwoCycles

/-!
# A cubic inequality from a test vector supported on the active lags and the identity
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {n : ℕ} {W : G → ℂ}


/-- Subtract three at the identity to form the test vector for the cubic bound. -/
noncomputable def adjust (W : G → ℂ) (x : G) : ℂ := W x - if x = 1 then 3 else 0

theorem on_diagonal (zero : W 1 = 0) : square (adjust W) = square W + 9 := by
  have point (x) : adjust W x * star (adjust W x) =
      W x * star (W x) + if x = 1 then 9 else 0 := by
    by_cases eq : x = 1
    · norm_num [eq,adjust,zero]
    simp [adjust,eq]
  simp only [square,point,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem mixed (zero : W 1 = 0) (inv : ∀ x, W x⁻¹ = star (W x)) :
    form W (adjust W) = form W W - 6 * square W := by
  have point (x y) :
      adjust W x * star (adjust W y) * W (x⁻¹*y) =
        W x * star (W y) * W (x⁻¹*y) -
        (if x = 1 then 3 * (W y * star (W y)) else 0) -
        (if y = 1 then 3 * (W x * star (W x)) else 0) := by
    by_cases a : x = 1 <;> by_cases b : y = 1 <;>
      simp [adjust,a,b,zero,inv] <;> ring
  unfold form
  simp only [point,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [sum_comm (f := fun x y => if x = 1 then 3 * (W y * star (W y)) else 0)]
  simp only [sum_ite_eq',mem_univ,ite_true,← mul_sum,square]
  ring

theorem positive_bound (pos : Positive W) (zero : W 1 = 0)
    (inv : ∀ x, W x⁻¹ = star (W x)) :
    42 * (square W).re - 216 ≤ 11 * (form W W).re := by
  have test := pos (adjust W)
  rw [on_diagonal zero,mixed zero inv] at test
  norm_num [Complex.mul_re] at test
  linarith

end ConductorDescent.Interval.Small.ElevenSites
