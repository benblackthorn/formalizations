module

public import ConductorDescent.Interval.FibreBounds

/-!
# Overlaps on an order-nine quotient

Each time on the quotient represents three lags. Over a
subset containing the origin and closed under squaring,
the sum of the two overlaps is forty-two per time plus
a single contribution of fourteen.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset
open scoped Classical

variable {H : Type v} [Group H] [Fintype H]

/-- The overlap of the populations in one row. -/
@[expose]
def dot (f : H → ℕ) (t : H) := ∑ x, f x * f (x*t)

/-- The paired overlap is a multiple of seven with prescribed totals. -/
@[expose]
def Totals (f g : H → ℕ) : Prop :=
  (∀ t, 7 ∣ dot f t + dot g t) ∧
  ∀ U : Finset H, 1 ∈ U → (∀ t ∈ U, t^2 ∈ U) →
    (∑ t ∈ U, (dot f t + dot g t)) = 42 * U.card + 14

variable {G : Type u} [Group G] [Fintype G] {S T : Finset G} {π : G →* H}

theorem three_above (n : Fintype.card G = 27) (nine : Fintype.card H = 9)
    (onto : Function.Surjective π) (t : H) : population π univ t = 3 := by
  have eq := card_quotient onto
  rw [n,nine] at eq
  rw [population_equal onto]
  omega

theorem totals (n : Fintype.card G = 27) (nine : Fintype.card H = 9)
    (onto : Function.Surjective π) (a : S.card = 14) (b : T.card = 14)
    (divides : ∀ t, 7 ∣ cross S t + cross T t) : Totals (population π S) (population π T) := by
  have e (t : H) : (∑ h with π h = t, (cross S h + cross T h)) +
      (dot (population π S) t + dot (population π T) t) = 84 := by
    unfold dot
    rw [← fibre_cuts,← fibre_cuts,← sum_add_distrib,← sum_add_distrib]
    have h (x : G) : cross S x + cross T x + (cuts S S x + cuts T T x) = 28 := by
      rw [add_add_add_comm,cross_add_overlap,cross_add_overlap,a,b]
    rw [sum_const_nat (fun x _ => h x)]
    change population π univ t * 28 = 84
    rw [three_above n nine onto]
  constructor
  · intro t
    have m : 7 ∣ ∑ h with π h = t, (cross S h + cross T h) := dvd_sum fun h _ => divides h
    have := e t
    omega
  intro U unit closed
  let K := univ.filter fun x => π x ∈ U
  have sub := subgroup_total (p := 7) n a b divides K (by simp [K,unit])
    (fun t ht => mem_filter.mpr ⟨mem_univ _,by
      rw [map_pow]; exact closed _ (mem_filter.mp ht).2⟩)
  have card : K.card = U.card * 3 := by
    unfold K
    rw [← sum_card_fiberwise_eq_card_filter]
    exact sum_const_nat fun t _ => three_above n nine onto t
  have eq := sum_congr (s₁ := U) rfl (fun t _ => e t)
  rw [sum_add_distrib,sum_fiberwise_eq_sum_filter univ U π (fun h => cross S h + cross T h),
    sum_const,smul_eq_mul] at eq
  unfold K at *
  omega

end ConductorDescent.Interval.Nine
