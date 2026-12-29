module

public import Cyc22FlatForwardRanks

public section

open scoped BigOperators Classical
noncomputable section
namespace RF.CyclicRootRoles.At22.Literal

open RF.FlatExact

theorem flatForm_rel_iff (a : Weight) :
    (∑ m : Mark, a m • flatForm m) = 0 ↔ dependence a := by
  constructor
  · intro rel i
    have ev := congrArg (fun f : Module.Dual ℂ Vec => f (Pi.single i 1)) rel
    have axis (m : Mark) : flatForm m (Pi.single i 1) = coefficient m i := by
      rw [flatForm_apply, form, Finset.sum_eq_single i]
      · simp
      · intro j _ ne
        simp [ne]
      · simp
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,axis,
      LinearMap.zero_apply] using ev
  · intro rel
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      LinearMap.zero_apply,flatForm_apply,form,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    exact Finset.sum_eq_zero fun k _ => by rw [rel k, zero_mul]

/-- The actual native circuit determines a nonempty proper closed
    connected labelled flat of codimension one at its original mask. -/
theorem flat_rank_of_circuitPoint {r : Mask} (c : circuitPoint r) :
    (flatLabels r).Nonempty ∧
    (∀ m, m ∉ flatLabels r → Module.finrank ℂ (incidentSpan flatForm (flatLabels r)) <
      Module.finrank ℂ (incidentSpan flatForm (insert m (flatLabels r)))) ∧
    Module.finrank ℂ (incidentSpan flatForm (flatLabels r)) + 1 = Module.finrank ℂ Vec ∧
    ¬ ∃ A B : Finset Mark, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      A ∪ B = flatLabels r ∧ Module.finrank ℂ (incidentSpan flatForm (flatLabels r)) =
        Module.finrank ℂ (incidentSpan flatForm A) +
          Module.finrank ℂ (incidentSpan flatForm B) := by
  obtain ⟨pr,_,⟨x,nx,hx,xline⟩,⟨d,_,ds,dep,dline⟩⟩ := c
  have nonempty : (flatLabels r).Nonempty := by
    obtain ⟨m,hm⟩ := pr.1
    exact ⟨m,(mem_flatLabels r m).mpr hm⟩
  have zero (m : Mark) : flatForm m x = 0 ↔ m ∈ flatLabels r := by
    rw [flatForm_apply,mem_flatLabels]
    exact hx m
  let W := incidentSpan flatForm (flatLabels r)
  have xmem : x ∈ W.dualCoannihilator := by
    apply (Submodule.mem_dualCoannihilator x).mpr
    intro f hf
    have sub : W ≤ LinearMap.ker (Module.Dual.eval ℂ Vec x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m,rfl⟩
      exact (zero _).mpr m.property
    exact sub hf
  have spanEq : W.dualCoannihilator = Submodule.span ℂ {x} := by
    apply le_antisymm
    · intro y hy
      have yz : commonZero r y := by
        intro m hm
        have member := form_mem flatForm ((mem_flatLabels r m).mpr hm)
        exact (flatForm_apply m y).symm.trans
          ((Submodule.mem_dualCoannihilator y).mp hy _ member)
      obtain ⟨a,ha⟩ := xline y yz
      exact Submodule.mem_span_singleton.mpr ⟨a,funext (fun i => (ha i).symm)⟩
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr xmem
  have dimension := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  rw [spanEq,finrank_span_singleton nx] at dimension
  refine ⟨nonempty,rank_gain_of_exact_zeros flatForm _ zero,dimension,?_⟩
  apply connected_of_unique_relation flatForm nonempty d
  · intro m
    exact (ds m).trans (mem_flatLabels r m).symm
  · exact (flatForm_rel_iff d).mpr dep
  · intro a h off
    apply dline a ((flatForm_rel_iff a).mp h)
    intro m hm
    exact off m (fun e => hm ((mem_flatLabels r m).mp e))

end RF.CyclicRootRoles.At22.Literal
end
