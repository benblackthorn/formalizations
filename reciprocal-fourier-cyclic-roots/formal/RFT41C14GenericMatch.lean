module

import RFT21ReadbackSeparationInterface
public import RFT41C14GenericSpan

public section

/- Test each subset of the 28 original addresses, not a quotient
   by equal characters, Fourier shifts, or row scalings. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
open scoped Classical

variable (q : ℂ)

theorem rank_law : Cap.Marginal (Cap.rowRank (L q)) := by
  let E := Cap.coordinates (ZMod 14)
  let : Module.Finite ℂ (Cap.Test (ZMod 14)) :=
    Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective
  exact Cap.row_law (L q)

theorem flat (J : Finset Mark) (i : Mark) :
    Cap.rowRank (L q) (insert i J) = Cap.rowRank (L q) J ↔
      ∀ v : V q, Interval.holds id J v.val → v.val i = 0 := by
  let E := Cap.coordinates (ZMod 14)
  let : Module.Finite ℂ (Cap.Test (ZMod 14)) :=
    Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective
  constructor
  · intro eq v zero
    have same : Cap.block (L q) J = Cap.block (L q) (insert i J) :=
      Submodule.eq_of_le_of_finrank_eq
        (Cap.block_mono (L q) (Finset.subset_insert i J)) eq.symm
    have mem : L q i ∈ Cap.block (L q) J := by
      rw [same]
      exact Submodule.subset_span ⟨i,Finset.mem_insert_self _ _,rfl⟩
    obtain ⟨x,hx⟩ := v.property
    rw [← hx] at zero ⊢
    exact on_span q J x zero mem
  · intro zero
    have mem : L q i ∈ Cap.block (L q) J := by
      by_contra no
      obtain ⟨x,hx,nz⟩ := Readback.apart (ZMod 14) _ _ no
      apply nz
      refine zero ⟨_,member q x⟩ ?_
      intro j hj
      exact hx (L q j) (Submodule.subset_span ⟨j,hj,rfl⟩)
    rw [Cap.rowRank,Cap.rowRank,Cap.block_same (L q) mem]

theorem original_match :
    Interval.Match (Cap.rowRank (L q)) ∅ Finset.univ id (V q) := by
  refine ⟨⟨fun _ _ h => h,fun i => Finset.mem_univ i,fun j _ => ⟨j,rfl⟩⟩,?_⟩
  intro J _ i
  rw [Finset.empty_union]
  exact flat q J i

theorem off_anchor : tone ≠ origin := by simp [tone,origin]

theorem no_coloop : spike tone ∉ V q := by
  intro h
  obtain ⟨x,hx⟩ := h
  have z (i : ZMod 14) : x i = 0 := by
    have a := congrFun hx (.inl i)
    simpa [at_time,spike,Cap.pulse,tone] using a
  have a := congrFun hx (.inr 0)
  simp [at_frequency,z,spike,Cap.pulse,tone] at a

theorem no_loop : ∃ v : V q, v.val tone ≠ 0 := by
  refine ⟨⟨_,member q (Cap.pulse (ZMod 14) 0)⟩,?_⟩
  change embed q (Cap.pulse (ZMod 14) 0) (.inr 0) ≠ 0
  rw [pulse_at]
  simp

end RF.T41.Fourteen.PhysicalLength.Nonresonant
