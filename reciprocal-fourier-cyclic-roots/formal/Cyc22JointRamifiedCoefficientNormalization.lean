module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.RingTheory.Ideal.Maps

public section

/-!
Joint integral normalization for the ramified C22 row argument.
Given one common denominator, a single failing divisor at one
original label bounds the number of common divisions. No DVR,
valuation choice, ring-of-integers instance, or Fourier rank is
assumed here. For the C22 application, I is the disjoint union of
the two labelled residue rows. One nonzero residue suffices;
we do not normalize the two sides separately.
-/

open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- A stopping power for just one coefficient suffices. Every output
coefficient is divided by the same power of the same element. -/
theorem c22_exists_joint_piPrimitive_of_stoppingPower {A I : Type*} [CommSemiring A]
    (π : A) (x : I → A) (i₀ : I) (N : ℕ) (hStop : ¬ π^N ∣ x i₀) :
    ∃ n : ℕ, ∃ y : I → A, (∀ i, x i = π^n*y i) ∧ ∃ j, ¬ π ∣ y j := by
  classical
  induction N generalizing x with
  | zero =>
      exact (hStop (by simp)).elim
  | succ N ih =>
      by_cases hAll : ∀ i, π ∣ x i
      · choose z hz using hAll
        have hNext : ¬ π^N ∣ z i₀ := by
          rintro ⟨w,hw⟩
          apply hStop
          refine ⟨w,?_⟩
          rw [hz i₀,hw,pow_succ',mul_assoc]
        obtain ⟨n,y,hEq,hPrim⟩ := ih z hNext
        refine ⟨n+1,y,fun i => ?_,hPrim⟩
        rw [hz i,hEq i,pow_succ',mul_assoc]
      · obtain ⟨i,hi⟩ := not_forall.mp hAll
        exact ⟨0,x,by simp,⟨i,hi⟩⟩

theorem c22_residue_zero_iff_pi_dvd_of_kernel {A k : Type*} [CommRing A] [CommRing k]
    (π : A) (ρ : A →+* k) (hKer : RingHom.ker ρ = Ideal.span ({π} : Set A))
    (a : A) : ρ a = 0 ↔ π ∣ a := by
  calc
    _ ↔ a ∈ RingHom.ker ρ := (RingHom.mem_ker (f := ρ)).symm
    _ ↔ _ := by rw [hKer,Ideal.mem_span_singleton]

/-- Actual field coefficients, already presented with one common
denominator. A residue map with the indicated principal kernel
supplies the last readback, without making any claim that nonzero
field coefficients must remain nonzero modulo π. -/
theorem c22_joint_integral_normalization_of_common_denominator
    {A K k I : Type*} [CommRing A] [Field K] [CommRing k] [Algebra A K]
    (hInj : Function.Injective (algebraMap A K)) (π : A) (hπ : π ≠ 0)
    (ρ : A →+* k) (hResidue : ∀ a : A, ρ a = 0 ↔ π ∣ a)
    (x : I → K) (d : A) (hd : d ≠ 0) (z : I → A)
    (hDen : ∀ i, algebraMap A K d * x i = algebraMap A K (z i))
    (i₀ : I) (N : ℕ) (hStop : ¬ π^N ∣ z i₀) :
    ∃ scale : K, scale ≠ 0 ∧ ∃ y : I → A,
      (∀ i, algebraMap A K (y i) = scale*x i) ∧ ∃ j, ρ (y j) ≠ 0 := by
  obtain ⟨n,y,hEq,hPrim⟩ := c22_exists_joint_piPrimitive_of_stoppingPower π z i₀ N hStop
  have hMapNonzero (a : A) (ha : a ≠ 0) : algebraMap A K a ≠ 0 :=
    fun h => ha (hInj (h.trans (map_zero (algebraMap A K)).symm))
  let β := (algebraMap A K π)^n
  have hβ : β ≠ 0 := pow_ne_zero _ (hMapNonzero π hπ)
  have hScale (i : I) : algebraMap A K d * x i = β * algebraMap A K (y i) := by
    rw [hDen i,hEq i,map_mul,map_pow]
  refine ⟨β⁻¹ * algebraMap A K d,mul_ne_zero (inv_ne_zero hβ) (hMapNonzero d hd),y,?_,?_⟩
  · intro i
    calc
      _ = β⁻¹ * (β * algebraMap A K (y i)) := by rw [← mul_assoc,inv_mul_cancel₀ hβ,one_mul]
      _ = _ := by rw [← hScale i,mul_assoc]
  · obtain ⟨j,hj⟩ := hPrim
    exact ⟨j,fun h => hj ((hResidue (y j)).mp h)⟩

/-- Pointwise fraction presentations already yield one denominator for
the entire finite labelled family. The product is over the original
labels, not the set of coefficient values. -/
theorem c22_exists_common_denominator_of_pointwise_fractions
    {A K I : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [Fintype I]
    (hFrac : ∀ t : K, ∃ d n : A, d ≠ 0 ∧ algebraMap A K d * t = algebraMap A K n)
    (x : I → K) :
    ∃ d : A, d ≠ 0 ∧ ∃ z : I → A,
      ∀ i, algebraMap A K d * x i = algebraMap A K (z i) := by
  classical
  choose d n hd hNum using fun i : I => hFrac (x i)
  let D : A := ∏ i : I, d i
  let z (i : I) : A := (∏ j ∈ (Finset.univ : Finset I).erase i, d j) * n i
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
  refine ⟨D,hD,z,?_⟩
  intro i
  have hProduct : (∏ j ∈ (Finset.univ : Finset I).erase i, d j) * d i = D :=
    Finset.prod_erase_mul (Finset.univ : Finset I) d (Finset.mem_univ i)
  rw [← hProduct,map_mul,mul_assoc,hNum i]
  exact (map_mul (algebraMap A K) _ _).symm

/-- The one-coordinate stopping hypothesis can be supplied from the
ambient pi-adic separation property after clearing denominators. -/
theorem c22_joint_integral_normalization_of_separation
    {A K k I : Type*} [CommRing A] [IsDomain A] [Field K] [CommRing k]
    [Algebra A K] [Fintype I]
    (hInj : Function.Injective (algebraMap A K)) (π : A) (hπ : π ≠ 0)
    (ρ : A →+* k) (hResidue : ∀ a : A, ρ a = 0 ↔ π ∣ a)
    (hFrac : ∀ t : K, ∃ d n : A, d ≠ 0 ∧ algebraMap A K d * t = algebraMap A K n)
    (hSep : ∀ a : A, a ≠ 0 → ∃ N : ℕ, ¬ π^N ∣ a)
    (x : I → K) (i₀ : I) (hx : x i₀ ≠ 0) :
    ∃ scale : K, scale ≠ 0 ∧ ∃ y : I → A,
      (∀ i, algebraMap A K (y i) = scale*x i) ∧ ∃ j, ρ (y j) ≠ 0 := by
  obtain ⟨d,hd,z,hDen⟩ := c22_exists_common_denominator_of_pointwise_fractions hFrac x
  have hMapD : algebraMap A K d ≠ 0 :=
    fun h => hd (hInj (h.trans (map_zero (algebraMap A K)).symm))
  have hz : z i₀ ≠ 0 := by
    intro h
    apply mul_ne_zero hMapD hx
    rw [hDen i₀,h,map_zero]
  obtain ⟨N,hN⟩ := hSep (z i₀) hz
  exact c22_joint_integral_normalization_of_common_denominator
    hInj π hπ ρ hResidue x d hd z hDen i₀ N hN

/-- Readback is at the field level, before reduction: every homogeneous
linear test has its exact original zero/nonzero status. In particular
the two coordinate tests and two prime Fourier tests use the same scale. -/
theorem c22_joint_scaled_linear_sum_eq_zero_iff {K I : Type*} [Field K] [Fintype I]
    (x y A : I → K) (scale : K) (hScaleNonzero : scale ≠ 0) (hScale : ∀ i, y i = scale*x i) :
    (∑ i : I, A i*y i) = 0 ↔ (∑ i : I, A i*x i) = 0 := by
  have hFactor : (∑ i : I, A i*y i) = scale*(∑ i : I, A i*x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hScale i]
    ring
  rw [hFactor]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hScaleNonzero,fun h => by rw [h,mul_zero]⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
