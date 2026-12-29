module

import RFT21ReadbackSeparationInterface
public import RFT21IntervalSeparation

public section

/- The actual printed signedBeta and the actual idealScheme are
   used unchanged. No Euler-characteristic or genericity input. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Readback
open Cap Deletion Deletion.Interval Pencil
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem flat_literal (J : Finset (Label G)) (i : Label G) :
    rowRank (literal G) (insert i J) = rowRank (literal G) J ↔
      ∀ v : space G, holds id J v.val → v.val i = 0 := by
  let : Module.Finite ℂ (Test G) :=
    Module.Finite.of_surjective (coordinates G).symm.toLinearMap (coordinates G).symm.surjective
  have eval (x : G → ℂ) (j : Label G) : literal G j x = forms G x j := by
    cases j with
    | inl g => rfl
    | inr χ => exact Cap.sum_action G (fun g => χ g) x
  constructor
  · intro eq v zero
    have same : block (literal G) J = block (literal G) (insert i J) :=
      Submodule.eq_of_le_of_finrank_eq
        (block_mono (literal G) (Finset.subset_insert i J)) eq.symm
    have mem : literal G i ∈ block (literal G) J := by
      rw [same]
      exact Submodule.subset_span ⟨i,Finset.mem_insert_self _ _,rfl⟩
    obtain ⟨x,hx⟩ := picked G v
    rw [← hx] at zero ⊢
    rw [← eval]
    exact vanish_span G J x (fun j hj => (eval x j).trans (zero j hj)) mem
  · intro zero
    have mem : literal G i ∈ block (literal G) J := by
      by_contra no
      obtain ⟨x,hx,nz⟩ := apart G _ _ no
      apply nz
      rw [eval]
      refine zero ⟨_,member G x⟩ ?_
      intro j hj
      change forms G x j = 0
      rw [← eval]
      exact hx (literal G j) (Submodule.subset_span ⟨j,hj,rfl⟩)
    rw [rowRank,rowRank,block_same (literal G) mem]

theorem original_match :
    Match (rowRank (literal G)) ∅ Finset.univ id (space G) := by
  refine ⟨⟨fun _ _ h => h,fun i => Finset.mem_univ i,fun j _ => ⟨j,rfl⟩⟩,?_⟩
  intro J _ i
  rw [Finset.empty_union]
  exact flat_literal G J i

theorem ideal_dimension :
    (Module.finrank ℂ (idealScheme G) : ℤ) = signedBeta G := by
  rw [dimension_read,← Cap.read_signed G]
  exact Deletion.Interval.comparison (Fintype.card G) (literal_law G)
    (original_match G) (central_admissible G) (origin G)

end Readback
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
