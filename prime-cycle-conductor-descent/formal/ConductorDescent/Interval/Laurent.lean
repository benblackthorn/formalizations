module

public import ConductorDescent.Statements.HeightData
import ConductorDescent.Interval.Parameters
import ConductorDescent.Interval.PrimeCounts
import ConductorDescent.Interval.Test
import ConductorDescent.Boundary.Roots

/-!
# Recovering every Laurent coefficient by finite averaging

Choose the averaging order strictly larger than the distance of any exponent
from the specified one. This works for negative as well as positive powers
and requires no bound on the permitted site heights.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

open Finset

variable {I : Type u} [Fintype I] {W : I → ℂ} {u : I → ℤ}

/-- A finite Laurent polynomial vanishing on the unit circle has zero
coefficient at every integral exponent. -/
theorem laurent_vanish
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∑ i, W i * z ^ u i = 0) (d : ℤ) :
    ∑ i with u i = d, W i = 0 := by
  let n := (∑ i, (u i - d).natAbs) + 1
  have hn : n ≠ 0 := Nat.succ_ne_zero _
  have hr := root_primitive n hn
  have hz : ‖root n‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hr.pow_eq_one hn
  have isolate (i : I) : (root n ^ (u i - d) = 1) ↔ u i = d := by
    refine ⟨fun e => ?_, by intro e; rw [e, sub_self, zpow_zero]⟩
    have dv : n ∣ (u i - d).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr ((hr.zpow_eq_one_iff_dvd _).mp e)
    have bound : (u i - d).natAbs < n := Nat.lt_succ_of_le
      (single_le_sum (f := fun j => (u j - d).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i))
    by_contra ne
    exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)) bound) dv
  have total (j : ℕ) : (∑ i, W i * (root n ^ (u i - d)) ^ j) = 0 := by
    have unit : ‖root n ^ j‖ = 1 := by rw [Complex.norm_pow, hz, one_pow]
    have swap (i : I) : (root n ^ (u i - d)) ^ j =
        (root n ^ j) ^ u i / (root n ^ j) ^ d := by
      rw [← zpow_sub₀ (unit_ne_zero unit), ← zpow_natCast, zpow_comm, zpow_natCast]
    simp only [swap, ← mul_assoc, div_eq_mul_inv, ← sum_mul, h _ unit, zero_mul]
  have avg := sum_eq_zero (s := range n) (fun j _ => total j)
  rw [sum_comm] at avg
  have term (i : I) : (∑ j ∈ range n, W i * (root n ^ (u i - d)) ^ j) =
      (if u i = d then W i else 0) * n := by
    rw [← mul_sum, letter_sum (root_zpow hr.pow_eq_one _)]
    simp only [isolate]
    split <;> simp
  simp only [term, ← sum_mul, ← sum_filter] at avg
  exact (mul_eq_zero.mp avg).resolve_right (Nat.cast_ne_zero.mpr hn)

/-- Changing the weights arbitrarily, subject to equality within each
original exponent, still gives zero. -/
theorem regroup_vanish (h : ∀ d : ℤ, ∑ i with u i = d, W i = 0) (v : I → ℂ)
    (eq : ∀ i j, u i = u j → v i = v j) : ∑ i, W i * v i = 0 := by
  have maps : ∀ i ∈ univ, u i ∈ univ.image u := fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨j, _, rfl⟩ := mem_image.mp hd
  calc
    _ = ∑ i with u i = u j, W i * v j :=
      sum_congr rfl fun i hi => congrArg (W i * ·) (eq i j (mem_filter.mp hi).2)
    _ = 0 := by rw [← sum_mul, h, zero_mul]

/-- Subtract the constant as an extra term. No condition on the coefficient
at zero is needed when the polynomial is only known to be constant. -/
private theorem laurent_constant (c : ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∑ i, W i * z ^ u i = c) {d : ℤ} (hd : d ≠ 0) :
    ∑ i with u i = d, W i = 0 := by
  let X : Option I → ℂ := fun i => i.elim (-c) W
  let a : Option I → ℤ := fun i => i.elim 0 u
  have vanish (z : ℂ) (hz : ‖z‖ = 1) : ∑ i, X i * z ^ a i = 0 := by
    rw [Fintype.sum_option]
    change -c * z ^ (0 : ℤ) + ∑ i, W i * z ^ u i = 0
    rw [h z hz, zpow_zero, mul_one, neg_add_cancel]
  have sum := laurent_vanish vanish d
  rw [sum_filter, Fintype.sum_option] at sum
  change (if (0 : ℤ) = d then -c else 0) + (∑ i, if u i = d then W i else 0) = 0 at sum
  rw [ite_eq_right hd.symm, zero_add, ← sum_filter] at sum
  exact sum

/-- The zero coefficient may be nonzero, provided the new weight there vanishes. -/
theorem regroup_nonzero (h : ∀ d : ℤ, d ≠ 0 → ∑ i with u i = d, W i = 0) (v : I → ℂ)
    (eq : ∀ i j, u i = u j → v i = v j) (zero : ∀ i, u i = 0 → v i = 0) :
    ∑ i, W i * v i = 0 := by
  let X (i : I) := if u i = 0 then 0 else W i
  have clear (d : ℤ) : ∑ i with u i = d, X i = 0 := by
    by_cases hd : d = 0
    · exact sum_eq_zero fun i hi => ite_eq_left ((mem_filter.mp hi).2.trans hd)
    rw [← h d hd]
    exact sum_congr rfl fun i hi => ite_eq_right (fun e => hd ((mem_filter.mp hi).2.symm.trans e))
  rw [← regroup_vanish clear v eq]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : u i = 0
  · rw [zero i hi, mul_zero, mul_zero]
  simp [X, hi]

variable {p : ℕ} {G : Type u} [Group G] [Fintype G]
  {P : OrderedRows G} {U V : SiteHeights G} {t : G}

/-- Comparing coefficients of the corrected products at a nonidentity lag
includes the two corrections together at difference zero. -/
theorem lag_coefficients (pair : P ∈ normalizedPairs p G) (pres : PreservesPooledLags P U)
    (ht : t ≠ 1) (d : ℤ) :
    ∑ i with heightDifference U t i = d, correctedList P.1 P.2 t i = 0 := by
  apply laurent_vanish
  intro z hz
  simp only [← corrected_rephase P U t hz, corrected_sum, pres z hz, pair.1.2.2 _ ht,
    add_neg_cancel]

/-- On arbitrary rows a fixed pooled lag is equivalent to the vanishing
of the nonconstant coefficients. The constant need not be zero. -/
theorem preserves_nonzero :
    PreservesPooledLags P U ↔ ∀ t : G, t ≠ 1 → ∀ d : ℤ, d ≠ 0 →
      ∑ i with heightDifference U t i = d, correctedList P.1 P.2 t i = 0 := by
  constructor
  · intro h x _ d hd
    apply laurent_constant (2 + (autocorrelation P.1 x + autocorrelation P.2 x)) _ hd
    intro z hz
    simp only [← corrected_rephase P U x hz, corrected_sum, h z hz]
  intro h z hz x
  by_cases hx : x = 1
  · subst x
    exact congrArg₂ (· + ·) (lag_one P.1 U.1 hz) (lag_one P.2 U.2 hz)
  have total := regroup_nonzero (h x hx) (fun i => z ^ heightDifference U x i - 1)
    (fun i j e => by rw [e]) (fun i e => by rw [e, zpow_zero, sub_self])
  simp only [mul_sub, mul_one, sum_sub_distrib, ← corrected_rephase P U x hz,
    corrected_sum, sub_eq_zero, add_right_inj] at total
  exact total

/-- Merging difference classes preserves the lags. The two correction
terms guarantee that the old class of zero maps to zero. -/
theorem preserves_regroup (pres : PreservesPooledLags P U)
    (eq : ∀ t : G, t ≠ 1 → ∀ i j, heightDifference U t i = heightDifference U t j →
      heightDifference V t i = heightDifference V t j) : PreservesPooledLags P V := by
  apply preserves_nonzero.mpr
  intro x hx d hd
  have total := regroup_nonzero (preserves_nonzero.mp pres x hx)
    (fun i => if heightDifference V x i = d then 1 else 0)
    (fun i j h => by rw [eq x hx i j h])
    (fun i h => ite_eq_right (show heightDifference V x i ≠ d by
      have e : heightDifference V x i = 0 := eq x hx i (.inl none) h
      exact fun g => hd (g.symm.trans e)))
  simpa only [mul_ite, mul_one, mul_zero, ← sum_filter] using total

end ConductorDescent.Interval
