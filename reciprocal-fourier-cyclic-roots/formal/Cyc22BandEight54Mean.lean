module

public import Cyc22BandEight54Relation
public import Cyc22BandEight64NoHoleUnequalQuartics
import Cyc22BandEight64NoHoleEqualMeanLiteralFactors
import Mathlib.Algebra.Polynomial.Degree.Operations

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open Polynomial
open scoped BigOperators
open NoHole64

noncomputable section

local notation "F₁₁" => ZMod 11

private theorem four_root_read (S : Finset F₁₁) (h4 : S.card = 4)
    (G : F₁₁[X]) (small : G.natDegree ≤ 4) (zero : ∀ z ∈ S,G.eval z = 0) :
    G.coeff 3 = -(∑ z ∈ S,z)*G.coeff 4 ∧ (G.coeff 4 = 0 → G = 0) := by
  have four : (∏ w ∈ S,(X - C w)).natDegree = 4 := by simp [h4]
  obtain ⟨Q,eq,_⟩ :=
    noHoleEqualMean_factor_literal_four S G zero (small.trans (by decide)) four
  have q0 : Q.natDegree ≤ 0 := by
    by_cases hQ : Q = 0
    · simp [hQ]
    have nz : (∏ w ∈ S,(X - C w)) ≠ 0 := by
      intro e
      simp [e] at four
    rw [eq,natDegree_mul nz hQ,four] at small
    omega
  rw [eq_C_of_natDegree_le_zero q0] at eq
  have top : G.coeff 4 = Q.coeff 0 := by
    rw [eq,coeff_mul_C,read_quartet S h4]
    simp [-map_sum, -map_prod]
  constructor
  · rw [top,eq,coeff_mul_C,read_quartet S h4]
    simp [-map_sum, -map_prod]
  · intro h
    rw [top] at h
    rw [eq,h,map_zero,mul_zero]

/-- The degree-four and degree-three coefficients on the two
labelled halves are the same since the correction has degree at most
two. This forces the same sum, even with repeated column keys. -/
theorem common_sum (t : Fin 8 → F₁₁) (zero : (signedLeading t).det = 0)
    (p : (evenSet t).card = 4) (n : (oddSet t).card = 4) :
    (∑ y ∈ evenSet t,y) = ∑ y ∈ oddSet t,y := by
  obtain ⟨G,D,g4,d2,hp,hn,nz⟩ := signed_pair t zero
  have small : (G+D).natDegree ≤ 4 :=
    (natDegree_add_le _ _).trans (max_le g4 (d2.trans (by decide)))
  obtain ⟨ep,zp⟩ := four_root_read _ p G g4 hp
  obtain ⟨en,zn⟩ := four_root_read _ n (G+D) small hn
  have top (i : ℕ) (hi : 2 < i) : (G+D).coeff i = G.coeff i := by
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt (d2.trans_lt hi),add_zero]
  rw [top 3 (by decide),top 4 (by decide)] at en
  have lead : G.coeff 4 ≠ 0 := by
    intro h
    have left := zp h
    have right := zn ((top 4 (by decide)).trans h)
    exact nz left (by simpa only [left,zero_add] using right)
  exact neg_inj.mp (mul_right_cancel₀ lead (ep.symm.trans en))

/-- At the original primitive phase, no fixed column normalization is an
assumption; only the actual within-layer cardinalities are needed. -/
theorem mean_necessary {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) (x t : Fin 8 → F₁₁)
    (hx : Function.Injective (firstFive x)) (hy : Function.Injective (lastThree x))
    (p : (evenSet t).card = 4) (n : (oddSet t).card = 4)
    (hz : (bank ξ (fun i => (x i).val) (fun j => (t j).val)).det = 0) :
    (∑ y ∈ evenSet t,y) = ∑ y ∈ oddSet t,y :=
  common_sum t (signed_leading_zero hξ x t hx hy hz) p n

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
