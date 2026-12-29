module

public import Cyc22PhysicalProjectiveDeconeAdapter
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/-! One-parity Fourier coefficients in an actual C22 tagged relation force antipodal coordinate
coefficients with the corresponding sign. The pairs use the original sites a and a+11 for a :
Fin 11. No condition is placed on the coordinate support before using the relation. No claim of
full parity-span, flatness, or no-coloop. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Site in the first half of the antipodal pairing. -/
@[expose] def c22AntipodalLowSite (a : Fin 11) : Fin 22 :=
  ⟨a.val, a.isLt.trans (by decide : (11 : ℕ) < 22)⟩

/-- Corresponding site eleven positions above the lower representative. -/
@[expose] def c22AntipodalHighSite (a : Fin 11) : Fin 22 :=
  ⟨a.val + 11, Nat.add_lt_add_right a.isLt 11⟩

theorem c22_primitive_pow_eleven_eq_neg_one (q : C22ProjectiveRoot) :
    q.val ^ (11 : ℕ) = -1 := by
  have hTwo : IsPrimitiveRoot (q.val ^ (11 : ℕ)) 2 :=
    q.property.pow_of_dvd (p := 11) (by decide) (by decide)
  exact hTwo.eq_neg_one_of_two_right

theorem c22PhysicalFourier_antipodal_coefficient (q : C22ProjectiveRoot)
    (j : Fin 22) (a : Fin 11) :
    (c22PhysicalProjectiveDecone q).coefficient (Sum.inr j) (c22AntipodalHighSite a) =
      (-1 : ℂ) ^ j.val *
        (c22PhysicalProjectiveDecone q).coefficient (Sum.inr j) (c22AntipodalLowSite a) := by
  simp only [c22PhysicalProjective_fourierCoefficient]
  change q.val ^ (j.val * (a.val + 11)) = (-1 : ℂ) ^ j.val * q.val ^ (j.val * a.val)
  calc
    _ = q.val ^ (j.val * a.val) * (q.val ^ (11 : ℕ)) ^ j.val := by
      rw [Nat.mul_add, pow_add, Nat.mul_comm j.val 11, pow_mul q.val 11 j.val]
    _ = _ := by rw [c22_primitive_pow_eleven_eq_neg_one q, mul_comm]

private theorem c22_neg_one_pow_eq_of_parity (j : Fin 22) (s : Fin 2)
    (h : j.val % 2 = s.val) : (-1 : ℂ) ^ j.val = (-1 : ℂ) ^ s.val := by
  have hTwo : (-1 : ℂ) ^ (2 : ℕ) = 1 := by simp [pow_two]
  calc
    _ = (-1 : ℂ) ^ (j.val % 2 + 2 * (j.val / 2)) :=
      congrArg (fun k : ℕ => (-1 : ℂ) ^ k) (Nat.mod_add_div j.val 2).symm
    _ = _ := by rw [pow_add, pow_mul, hTwo, one_pow, mul_one, h]

private theorem c22_coordinateCoeff_eq_neg_fourierSum (q : C22ProjectiveRoot)
    (c : FourierTag22 → ℂ)
    (hRel : (∑ i : FourierTag22, c i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (a : Fin 22) :
    c (Sum.inl a) =
      -(∑ j : Fin 22, c (Sum.inr j) *
          (c22PhysicalProjectiveDecone q).coefficient (Sum.inr j) a) := by
  let D := c22PhysicalProjectiveDecone q
  have hAt : (∑ i : FourierTag22, c i * D.coefficient i a) = 0 := by
    simpa only [ProjectiveDeconeData.coefficient, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, LinearMap.zero_apply] using
      congrArg (fun f : C22ProjectiveForm => f (coordinateVector a)) hRel
  have hCoord : (∑ i : Fin 22, c (Sum.inl i) * D.coefficient (Sum.inl i) a) = c (Sum.inl a) := by
    calc
      _ = c (Sum.inl a) * D.coefficient (Sum.inl a) a := by
        refine Finset.sum_eq_single a ?_ ?_
        · intro i _ hne
          rw [c22PhysicalProjective_coordinateCoefficient q i a, ite_eq_right hne.symm, mul_zero]
        · intro h
          exact (h (Finset.mem_univ a)).elim
      _ = _ := by rw [c22PhysicalProjective_coordinateCoefficient q a a, ite_eq_left rfl, mul_one]
  rw [Fintype.sum_sum_type, hCoord] at hAt
  exact eq_neg_of_add_eq_zero_left hAt

/-- Half-turn phase and nonzero support agree on each original coordinate pair. -/
theorem c22Actual_coordinate_antipodal_of_oneParity_fourierRelation
    (q : C22ProjectiveRoot) (c : FourierTag22 → ℂ) (s : Fin 2)
    (hRel : (∑ i : FourierTag22, c i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hParity : ∀ j : Fin 22, c (Sum.inr j) ≠ 0 → j.val % 2 = s.val)
    (a : Fin 11) :
    c (Sum.inl (c22AntipodalHighSite a)) =
        (-1 : ℂ) ^ s.val * c (Sum.inl (c22AntipodalLowSite a)) ∧
      (c (Sum.inl (c22AntipodalHighSite a)) ≠ 0 ↔ c (Sum.inl (c22AntipodalLowSite a)) ≠ 0) := by
  let D := c22PhysicalProjectiveDecone q
  have hSum : (∑ j : Fin 22, c (Sum.inr j) * D.coefficient (Sum.inr j) (c22AntipodalHighSite a)) =
      (-1 : ℂ) ^ s.val *
        (∑ j : Fin 22, c (Sum.inr j) * D.coefficient (Sum.inr j) (c22AntipodalLowSite a)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases hz : c (Sum.inr j) = 0
    · simp only [hz, zero_mul, mul_zero]
    · rw [c22PhysicalFourier_antipodal_coefficient q j a,
        c22_neg_one_pow_eq_of_parity j s (hParity j hz)]
      exact mul_left_comm _ _ _
  have hCoeff : c (Sum.inl (c22AntipodalHighSite a)) =
      (-1 : ℂ) ^ s.val * c (Sum.inl (c22AntipodalLowSite a)) := by
    rw [c22_coordinateCoeff_eq_neg_fourierSum q c hRel (c22AntipodalHighSite a),
        c22_coordinateCoeff_eq_neg_fourierSum q c hRel (c22AntipodalLowSite a), hSum, mul_neg]
  refine ⟨hCoeff, ?_⟩
  rw [hCoeff]
  constructor
  · intro hn h0
    exact hn (by rw [h0, mul_zero])
  · intro hn
    exact mul_ne_zero (pow_ne_zero _ (by simp : (-1 : ℂ) ≠ 0)) hn

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
