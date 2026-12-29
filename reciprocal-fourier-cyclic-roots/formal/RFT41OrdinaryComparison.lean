module

public import RFT41OrdinaryLaw
public import RFT41OrdinaryHomeo
import Mathlib.LinearAlgebra.Dual.Lemmas

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E)

theorem projective_chart (j : I) (m : OpenMV (flat L j ∅)) :
    Tame (complement L) ∧
    signedBeta L = (-1 : ℤ) ^ (finrank ℂ E - 1) * ordChi (complement L) := by
  obtain ⟨ht, hχ⟩ := via_equiv (decone L j).toHomotopyEquiv (chart_tame L j m)
  refine ⟨ht, ?_⟩
  rw [hχ]
  exact signed_on_chart L j singular (singular_law L j m)

omit [DecidableEq I] in
theorem projective_void [IsEmpty I] (he : spanRows L Finset.univ = ⊤) :
    Tame (complement L) ∧
    signedBeta L = (-1 : ℤ) ^ (finrank ℂ E - 1) * ordChi (complement L) := by
  have h0 : ∀ J, spanRows L J = ⊥ := by
    intro J
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨i, _, _⟩
    exact isEmptyElim i
  have hE : finrank ℂ E = 0 := by
    calc
      finrank ℂ E = finrank ℂ (spanRows L Finset.univ) := by
        rw [he, finrank_top, Subspace.dual_finrank_eq]
      _ = 0 := by rw [h0, finrank_bot]
  let : Subsingleton E := (Module.finrank_zero_iff (R := ℂ)).mp hE
  let : IsEmpty (complement L) :=
    ⟨fun p => p.val.rep_ne_zero (Subsingleton.elim _ _)⟩
  obtain ⟨ht, hχ⟩ := empty_chi (complement L)
  refine ⟨ht, ?_⟩
  rw [hχ, signedBeta]
  simp [hE, h0]

/-- A single gauge suffices whenever the label set is inhabited. -/
abbrev OneGauge : Prop := IsEmpty I ∨ ∃ j, OpenMV (flat L j ∅)

theorem projective_signed (m : OneGauge L) (he : spanRows L Finset.univ = ⊤) :
    Tame (complement L) ∧
    signedBeta L = (-1 : ℤ) ^ (finrank ℂ E - 1) * ordChi (complement L) := by
  rcases m with h | ⟨j, hj⟩
  · let := h
    exact projective_void L he
  · exact projective_chart L j hj

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
