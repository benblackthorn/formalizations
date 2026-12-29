module

public import Cyc22ActualPureFourierPrimeSupportBound
public import RFProtected_Legendre_Kary_Signed_PrimeFourierMinor
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section

/-! Full restricted span on the low representatives of the complementary antipodal pairs of an
actual pure Fourier C22 relation. Keep the original Fourier labels; divide j by two only to
select a prime minor at q². The phase q^(sa) multiplying each restricted coordinate is nonzero.
No actual flat membership, odd singleton, or mixed support theorem. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Residues where the lower antipodal coordinate profile vanishes. -/
@[expose] def c22ComplementaryPairResidues (c : FourierTag22 → ℂ) : Finset (ZMod 11) :=
  (supportSites (c22AntipodalCoordinateProfile c))ᶜ

/-- Physical Fourier coefficient restricted to the lower sites. -/
@[expose] def c22LowRestrictedFourierForm (q : C22ProjectiveRoot)
    (T : Finset (ZMod 11)) (j : Fin 22) (a : ↥T) : ℂ :=
  (c22PhysicalProjectiveDecone q).coefficient (Sum.inr j)
    (c22AntipodalLowSite ⟨a.val.val, ZMod.val_lt a.val⟩)

private def c22FrequencyHalfResidue (j : Fin 22) : ZMod 11 :=
  ((j.val / 2 : ℕ) : ZMod 11)

private theorem c22FrequencyHalfResidue_val (j : Fin 22) :
    (c22FrequencyHalfResidue j).val = j.val / 2 := by
  change ((j.val / 2 : ℕ) : ZMod 11).val = j.val / 2
  apply ZMod.val_natCast_of_lt
  have h := j.isLt
  omega

private theorem c22FrequencyHalfResidue_inj_of_sameParity
    (s : Fin 2) (j k : Fin 22) (hj : j.val % 2 = s.val) (hk : k.val % 2 = s.val)
    (h : c22FrequencyHalfResidue j = c22FrequencyHalfResidue k) : j = k := by
  have hd := congrArg (fun r : ZMod 11 => r.val) h
  rw [c22FrequencyHalfResidue_val j, c22FrequencyHalfResidue_val k] at hd
  have hJ := Nat.mod_add_div j.val 2
  have hK := Nat.mod_add_div k.val 2
  apply Fin.ext
  omega

private theorem c22LowRestrictedFourierForm_phase (q : C22ProjectiveRoot) (s : Fin 2)
    (T : Finset (ZMod 11)) (j : Fin 22) (hj : j.val % 2 = s.val) (a : ↥T) :
    c22LowRestrictedFourierForm q T j a =
      (q.val ^ (2 : ℕ)) ^ ((c22FrequencyHalfResidue j).val * a.val.val) *
        q.val ^ (s.val * a.val.val) := by
  unfold c22LowRestrictedFourierForm
  rw [c22PhysicalProjective_fourierCoefficient]
  change q.val ^ (j.val * a.val.val) = _
  rw [c22FrequencyHalfResidue_val]
  have hJ : j.val = 2 * (j.val / 2) + s.val := by
    have h := Nat.mod_add_div j.val 2
    omega
  have hExp : j.val * a.val.val = 2 * ((j.val / 2) * a.val.val) + s.val * a.val.val := by
    calc
      _ = (2 * (j.val / 2) + s.val) * a.val.val :=
        congrArg (fun n : ℕ => n * a.val.val) hJ
      _ = _ := by rw [Nat.add_mul, Nat.mul_assoc]
  rw [hExp, pow_add, pow_mul q.val 2 ((j.val / 2) * a.val.val)]

private theorem c22LowRestrictedFourier_span_eq_top_of_card_le (q : C22ProjectiveRoot)
    (s : Fin 2) (S : Finset (Fin 22)) (T : Finset (ZMod 11))
    (hParity : ∀ j ∈ S, j.val % 2 = s.val) (hSize : T.card ≤ S.card) :
    Submodule.span ℂ (Set.range (fun j : ↥S => c22LowRestrictedFourierForm q T j.val)) = ⊤ := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨S₀, hSub, hS₀⟩ := Finset.exists_subset_card_eq hSize
  let eS : Fin T.card ≃ ↥S₀ :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hS₀)).symm
  let eT : Fin T.card ≃ ↥T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let j (i : Fin T.card) : Fin 22 := (eS i).val
  have hSelected (i : Fin T.card) : j i ∈ S := hSub (eS i).property
  let v (i : Fin T.card) : ZMod 11 := c22FrequencyHalfResidue (j i)
  let a (k : Fin T.card) : ZMod 11 := (eT k).val
  have hv : Function.Injective v := by
    intro i k he
    apply eS.injective
    apply Subtype.ext
    exact c22FrequencyHalfResidue_inj_of_sameParity s (j i) (j k)
      (hParity (j i) (hSelected i)) (hParity (j k) (hSelected k)) he
  have ha : Function.Injective a := fun i k h => eT.injective (Subtype.ext h)
  have hRoot : IsPrimitiveRoot (q.val ^ (2 : ℕ)) 11 :=
    q.property.pow_of_dvd (p := 2) (by decide) (by decide)
  let A := Matrix.of (fun i k : Fin T.card => (q.val ^ (2 : ℕ)) ^ ((v i).val * (a k).val))
  have hDet : A.det ≠ 0 := prime_fourier_minor hRoot v a hv ha
  have hUnit : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hDet)
  apply top_unique
  intro x _
  let phase (k : Fin T.card) : ℂ := q.val ^ (s.val * (a k).val)
  let target (k : Fin T.card) : ℂ := x (eT k) / phase k
  obtain ⟨w, hw⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hUnit target
  have hMem : (∑ i : Fin T.card, w i • c22LowRestrictedFourierForm q T (j i)) ∈
      Submodule.span ℂ (Set.range (fun h : ↥S => c22LowRestrictedFourierForm q T h.val)) := by
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨j i, hSelected i⟩, rfl⟩
  have hRep : (∑ i : Fin T.card, w i • c22LowRestrictedFourierForm q T (j i)) = x := by
    funext u
    obtain ⟨k, rfl⟩ := eT.surjective u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hAt : (∑ i : Fin T.card, w i * A i k) = target k := by
      simpa only [Matrix.vecMul_apply_eq_sum] using congrFun hw k
    have hPhase : phase k ≠ 0 := pow_ne_zero _ (q.property.ne_zero (by decide : (22 : ℕ) ≠ 0))
    calc
      _ = ∑ i : Fin T.card, w i * (A i k * phase k) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        exact congrArg (fun z : ℂ => w i * z)
          (c22LowRestrictedFourierForm_phase q s T (j i) (hParity (j i) (hSelected i)) (eT k))
      _ = (∑ i : Fin T.card, w i * A i k) * phase k := by
        simp only [Finset.sum_mul, mul_assoc]
      _ = _ := by
        rw [hAt]
        exact div_mul_cancel₀ _ hPhase
  exact hRep ▸ hMem

/-- The actually supported Fourier forms span every restriction to the low
representatives of the complementary antipodal pairs. -/
theorem c22Actual_pureFourier_complementaryLow_span_eq_top (q : C22ProjectiveRoot)
    (c : FourierTag22 → ℂ) (s : Fin 2) (hc : c ≠ 0)
    (hRel : (∑ i : FourierTag22, c i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hParity : ∀ j : Fin 22, c (Sum.inr j) ≠ 0 → j.val % 2 = s.val) :
    Submodule.span ℂ (Set.range (fun j : ↥(c22ActualFourierCoeffSupport c) =>
      c22LowRestrictedFourierForm q (c22ComplementaryPairResidues c) j.val)) = ⊤ := by
  refine c22LowRestrictedFourier_span_eq_top_of_card_le q s _ _ ?_ ?_
  · intro j hj
    apply hParity
    simpa only [c22ActualFourierCoeffSupport, Finset.mem_filter, Finset.mem_univ, true_and] using hj
  · have hBound := c22Actual_pureFourierRelation_primeSupport_bound q c s hc hRel hParity
    have hTotal : (c22ComplementaryPairResidues c).card +
        (supportSites (c22AntipodalCoordinateProfile c)).card = 11 := by
      simpa only [c22ComplementaryPairResidues, ZMod.card] using
        Finset.card_compl_add_card (supportSites (c22AntipodalCoordinateProfile c))
    omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
