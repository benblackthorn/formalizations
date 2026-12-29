module

public import RFFiniteHyperplaneAvoidance
public import Mathlib.LinearAlgebra.Dual.Lemmas

public section

namespace RF.FlatExact
open scoped Classical

variable {E ι : Type*} [AddCommGroup E] [Module ℂ E]
variable [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι]

/-- Keep the labelled family; no quotient by repeated forms is taken. -/
abbrev incidentSpan (L : ι → Module.Dual ℂ E) (S : Finset ι) :
    Submodule ℂ (Module.Dual ℂ E) :=
  Submodule.span ℂ (Set.range fun i : ↥S => L i.val)

omit [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι] in
theorem form_mem (L : ι → Module.Dual ℂ E) {S : Finset ι} {i : ι}
    (hi : i ∈ S) : L i ∈ incidentSpan L S :=
  Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

omit [FiniteDimensional ℂ E] [Fintype ι] in
theorem outside_of_rank_gain (L : ι → Module.Dual ℂ E) (S : Finset ι)
    (i : ι) (gain : Module.finrank ℂ (incidentSpan L S) <
      Module.finrank ℂ (incidentSpan L (insert i S))) :
    L i ∉ incidentSpan L S := by
  intro mem
  have same : incidentSpan L (insert i S) = incidentSpan L S := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      rcases Finset.mem_insert.mp j.property with eq|old
      · change L j.val ∈ incidentSpan L S
        rw [eq]
        exact mem
      · exact form_mem L old
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact form_mem L (Finset.mem_insert_of_mem j.property)
  rw [same] at gain
  exact (Nat.lt_irrefl _) gain

/-- An outside form cannot restrict to zero on the common incident
    kernel: its membership in the incident span would follow by
    finite-dimensional double annihilation. -/
theorem restriction_ne_zero (W : Submodule ℂ (Module.Dual ℂ E))
    (f : Module.Dual ℂ E) (outside : f ∉ W) :
    f.comp W.dualCoannihilator.subtype ≠ 0 := by
  intro zero
  apply outside
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)]
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro x hx
  have q := congrArg (fun g : W.dualCoannihilator →ₗ[ℂ] ℂ => g ⟨x,hx⟩) zero
  exact q

/-- Exact original zeros for a proper closed labelled set. The rank
    hypothesis is the insertion test in the archived flat predicate. -/
theorem exists_exact_zero_of_rank_gain
    (L : ι → Module.Dual ℂ E) (S : Finset ι)
    (gain : ∀ i, i ∉ S → Module.finrank ℂ (incidentSpan L S) <
      Module.finrank ℂ (incidentSpan L (insert i S)))
    (proper : ∃ i, i ∉ S) :
    ∃ x : E, x ≠ 0 ∧ ∀ i, L i x = 0 ↔ i ∈ S := by
  let W := incidentSpan L S
  let K := W.dualCoannihilator
  let f (i : {i : ι // i ∉ S}) : K →ₗ[ℂ] ℂ := (L i.val).comp K.subtype
  have active (i : {i : ι // i ∉ S}) : f i ≠ 0 :=
    restriction_ne_zero W (L i.val)
      (outside_of_rank_gain L S i.val (gain i.val i.property))
  obtain ⟨x, hx⟩ := RF.FiniteHyperplane.exists_forall_ne_zero f active
  have vanish (i : ι) (hi : i ∈ S) : L i x.val = 0 :=
    (Submodule.mem_dualCoannihilator x.val).mp x.property (L i) (form_mem L hi)
  have notVanish (i : ι) (hi : i ∉ S) : L i x.val ≠ 0 := hx ⟨i,hi⟩
  obtain ⟨j,hj⟩ := proper
  refine ⟨x.val, fun zero => notVanish j hj (zero.symm ▸ (L j).map_zero), ?_⟩
  intro i
  exact ⟨fun z => Classical.byContradiction (fun h => notVanish i h z), vanish i⟩

end RF.FlatExact
end
