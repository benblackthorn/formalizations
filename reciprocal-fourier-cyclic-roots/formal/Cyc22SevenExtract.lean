module

public import Cyc22SevenRowsFromRank

/-!
# Native majority-seven candidate over the original masks
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore}

private theorem row_labels (R : Rows q U V) (x : F) :
    c22ActualSiteParity (c22ActualSiteAtCRT R.α x) = R.α ∧
    c22ActualSiteResidue (c22ActualSiteAtCRT R.α x) = x :=
  ⟨c22ActualSiteAtCRT_parity _ _, c22ActualSiteAtCRT_residue _ _⟩

/-- The native child and majority condition alone supply all physical parameters. -/
theorem extract (hc : (U,V) ∈ positiveSites q 8 9) (hu : majority U = 7) :
    Nonempty (Rows q U V) ∧ Nonempty (Columns V) := by
  obtain ⟨hU, hV, hk, ht⟩ := original_shape q U V hc hu
  have hr : (c22OrderedFourierMinor q U V).rank < U.card := by
    rw [EightField.nine_rank hc, hU]
    decide
  exact ⟨rows_exist q U V hU hu hr, columns_exist V hV hk ht⟩

/-- This works before any classification of the minority colour. -/
theorem singleton_ne (R : Rows q U V) (C : Columns V) : R.B ≠ 0 := by
  intro h
  have hz := original_majority_zero q R.M R.card (c22ActualSiteAtCRT R.α)
    R.α (fun x _ => row_labels R x) C.col C.z C.d
    C.hd C.label R.A (fun r hp hm => by
      simpa only [entrySum, h, zero_mul, add_zero] using R.zero _ (C.inside r hp hm))
  rcases R.nontrivial with hn | ⟨x, hx, hn⟩
  · exact hn h
  · exact hn (hz x hx)

/-- Read the normalized majority fit on every surviving label, for arbitrary E. -/
theorem normalized_fit (R : Rows q U V) (C : Columns V)
    (r : F) (hp : r ≠ 1) (hm : r ≠ -1) :
    majorityWave q R.M (c22ActualSiteResidue R.j) C.z C.d
      (fun x => -C.η / R.B * R.A x) r = colourSign C.E r := by
  let y := c22ActualSiteResidue R.j
  let v := C.z+C.d*r
  let e := (-1 : ℂ) ^ (c22ActualSiteParity (C.col r)).val
  have he : e*e = 1 := by unfold e; rw [← mul_pow]; simp
  have hn : e ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hv : c22ActualSiteResidue (C.col r) = (v-1)+1 :=
    (C.label r hp hm).trans (sub_add_cancel v 1).symm
  have hi : e * (-1 : ℂ) ^ (c22ActualSiteParity (C.col r)).val = (ink 1 : ℂ) :=
    he.trans (by simp [ink])
  have hz := (entry_iff q R.M (c22ActualSiteAtCRT R.α) R.j R.α R.opposite
    (fun x _ => row_labels R x) R.A R.B e hn
    (C.col r) (v-1) 1 hv hi).mp (R.zero _ (C.inside r hp hm))
  let g := majorityWave q R.M y C.z C.d R.A r
  have hg : e*g = -R.B := by
    rw [← sub_eq_zero, sub_neg_eq_add]
    have hone : (ink 1 : ℂ) = 1 := by simp [ink]
    simpa only [residual, majorityWave, one_mul, sub_add_cancel, hone, mul_one, y, v, g]
      using hz
  rw [← C.sign r hp hm]
  change _ = C.η * e
  calc
    _ = -C.η / R.B * g := by
      unfold g
      rw [majorityWave, majorityWave, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = C.η * e := by
      apply mul_right_cancel₀ (singleton_ne R C)
      calc
        _ = (-C.η / R.B * R.B) * g := by ring
        _ = -C.η * g := by rw [div_mul_cancel₀ _ (singleton_ne R C)]
        _ = -C.η * (e*e) * g := by rw [he, mul_one]
        _ = -(C.η * e) * (e*g) := by ring
        _ = _ := by rw [hg]; ring

/-- Every genuine residual with majority seven must give a different colour.
It is not assumed to come with any externally supplied labels, transform or rank. -/
theorem residual_colours (hc : (U,V) ∈ positiveSites q 8 9) (hu : majority U = 7)
    (hn : (U,V) ∉ EightField.deleted) :
    ∃ R : Rows q U V, ∃ C : Columns V, R.B ≠ 0 ∧
      C.E ≠ plus ∧ C.E ≠ minus ∧ C.E ≠ symmetricColour := by
  obtain ⟨⟨R⟩, ⟨C⟩⟩ := extract hc hu
  have he : ¬ (C.E = plus ∨ C.E = minus) := by
    intro h
    exact hn (signed_child_deleted q U V hc R.M R.card
      (c22ActualSiteAtCRT R.α) R.j R.α R.opposite
      (fun x _ => row_labels R x) R.inside R.single R.A R.B C.η R.nontrivial C.col C.z C.d C.hd
      C.label C.inside C.E h C.sign (fun r hp hm => R.zero _ (C.inside r hp hm))).1
  refine ⟨R, C, singleton_ne R C, fun h => he (.inl h), fun h => he (.inr h), ?_⟩
  intro hs
  apply symmetric_fit_impossible q R.M R.card (c22ActualSiteResidue R.j) C.z C.d
    C.hd (fun x => -C.η / R.B * R.A x)
  intro r hp hm
  have hz := normalized_fit R C r hp hm
  rw [hs] at hz
  exact hz

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
