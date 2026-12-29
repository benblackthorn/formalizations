module

public import Cyc22L198FlatNativeProducer

public section

open scoped BigOperators Classical
noncomputable section
namespace RF.FlatExact

variable {E ι : Type*} [AddCommGroup E] [Module ℂ E]
variable [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Exact primal zeros certify flatness by strict insertion rank, not
    just by a separate Boolean support test. -/
theorem rank_gain_of_exact_zeros (L : ι → Module.Dual ℂ E) (S : Finset ι)
    {x : E} (hx : ∀ i, L i x = 0 ↔ i ∈ S) :
    ∀ i, i ∉ S → Module.finrank ℂ (incidentSpan L S) <
      Module.finrank ℂ (incidentSpan L (insert i S)) := by
  intro i outside
  have ann : x ∈ (incidentSpan L S).dualCoannihilator := by
    apply (Submodule.mem_dualCoannihilator x).mpr
    intro f hf
    have sub : incidentSpan L S ≤ LinearMap.ker (Module.Dual.eval ℂ E x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (hx _).mpr j.property
    exact sub hf
  have ne : L i ∉ incidentSpan L S := fun hi =>
    outside ((hx i).mp ((Submodule.mem_dualCoannihilator x).mp ann _ hi))
  rw [insert_span,Submodule.finrank_sup_span_singleton ne]
  exact Nat.lt_succ_self _

omit [FiniteDimensional ℂ E] in
theorem proper_subset_rank (L : ι → Module.Dual ℂ E) {S T : Finset ι}
    (le : T ⊆ S) (strict : T ≠ S)
    (d : ι → ℂ) (ds : ∀ i, d i ≠ 0 ↔ i ∈ S)
    (unique : ∀ a : ι → ℂ, (∑ i, a i • L i) = 0 →
      (∀ i, i ∉ S → a i = 0) → ∃ c : ℂ, ∀ i, a i = c * d i) :
    Module.finrank ℂ (incidentSpan L T) = T.card := by
  have ind : LinearIndependent ℂ (fun i : ↥T => L i.val) := by
    apply Fintype.linearIndependent_iff.mpr
    intro b hb
    let a : ι → ℂ := fun i => if h : i ∈ T then b ⟨i,h⟩ else 0
    have total : (∑ i, a i • L i) = 0 := by
      calc
        _ = ∑ i ∈ T, a i • L i := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ off
          simp [a,off]
        _ = ∑ i : ↥T, b i • L i.val := by
          rw [Finset.sum_subtype T (fun _ => Iff.rfl)]
          apply Finset.sum_congr rfl
          intro i _
          simp [a,i.property]
        _ = 0 := hb
    obtain ⟨c,hc⟩ := unique a total (fun i out => dite_eq_right (fun hi => out (le hi)))
    have missing : ∃ j ∈ S, j ∉ T := by
      by_contra none
      apply strict
      apply Finset.Subset.antisymm le
      intro j hj
      exact Classical.byContradiction (fun ht => none ⟨j,hj,ht⟩)
    obtain ⟨j,hj,ht⟩ := missing
    have cz : c = 0 := by
      have eq := hc j
      simp only [a,dite_eq_right ht] at eq
      exact (mul_eq_zero.mp eq.symm).resolve_right ((ds j).mpr hj)
    intro i
    simpa [a,i.property,cz] using hc i.val
  exact (finrank_span_eq_card ind).trans (Fintype.card_coe T)

omit [FiniteDimensional ℂ E] in
/-- Minimal dependence makes an additive-rank partition impossible.
    All labels, including the witness used to erase one slot, remain
    indexed by the original finite set. -/
theorem connected_of_unique_relation (L : ι → Module.Dual ℂ E) {S : Finset ι}
    (nonempty : S.Nonempty)
    (d : ι → ℂ) (ds : ∀ i, d i ≠ 0 ↔ i ∈ S)
    (rel : (∑ i, d i • L i) = 0)
    (unique : ∀ a : ι → ℂ, (∑ i, a i • L i) = 0 →
      (∀ i, i ∉ S → a i = 0) → ∃ c : ℂ, ∀ i, a i = c * d i) :
    ¬ ∃ A B : Finset ι, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      A ∪ B = S ∧ Module.finrank ℂ (incidentSpan L S) =
        Module.finrank ℂ (incidentSpan L A) + Module.finrank ℂ (incidentSpan L B) := by
  obtain ⟨i,hi⟩ := nonempty
  let T := S.erase i
  have total : (∑ j ∈ S, d j • L j) = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ S) (fun j _ out => by
      have z : d j = 0 := Classical.byContradiction (fun nz => out ((ds j).mp nz))
      rw [z,zero_smul])]
    exact rel
  have step : (∑ j ∈ T, d j • L j) + d i • L i = 0 :=
    (Finset.sum_erase_add S (fun j => d j • L j) hi).trans total
  have sum_mem : (∑ j ∈ T, d j • L j) ∈ incidentSpan L T :=
    Submodule.sum_mem _ (fun j hj => Submodule.smul_mem _ _ (form_mem L hj))
  have hz : d i • L i = -(∑ j ∈ T, d j • L j) := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [add_comm]
    exact step
  have scaled : d i • L i ∈ incidentSpan L T := hz.symm ▸ Submodule.neg_mem _ sum_mem
  have li := Submodule.smul_mem (incidentSpan L T) (d i)⁻¹ scaled
  rw [smul_smul,inv_mul_cancel₀ ((ds i).mpr hi),one_smul] at li
  have spanEq : incidentSpan L S = incidentSpan L T := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      by_cases eq : j.val = i
      · change L j.val ∈ incidentSpan L T
        rwa [eq]
      · exact form_mem L (Finset.mem_erase.mpr ⟨eq,j.property⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact form_mem L (Finset.mem_erase.mp j.property).2
  have strict : T ≠ S := fun eq => (Finset.notMem_erase i S) (show i ∈ T by rwa [eq])
  have full : Module.finrank ℂ (incidentSpan L S) = S.card - 1 := by
    rw [spanEq,proper_subset_rank L (Finset.erase_subset i S) strict d ds unique,
      show T.card = S.card - 1 from Finset.card_erase_of_mem hi]
  rintro ⟨A,B,na,nb,dis,all,add⟩
  have sa : A ⊆ S := all ▸ Finset.subset_union_left
  have sb : B ⊆ S := all ▸ Finset.subset_union_right
  have aStrict : A ≠ S := by
    obtain ⟨j,hj⟩ := nb
    exact fun eq => (Finset.disjoint_left.mp dis) (eq.symm ▸ sb hj) hj
  have bStrict : B ≠ S := by
    obtain ⟨j,hj⟩ := na
    exact fun eq => (Finset.disjoint_left.mp dis) hj (eq.symm ▸ sa hj)
  rw [full,proper_subset_rank L sa aStrict d ds unique,
    proper_subset_rank L sb bStrict d ds unique] at add
  have card : S.card = A.card + B.card := all ▸ Finset.card_union_of_disjoint dis
  exact (Nat.sub_lt (Finset.card_pos.mpr ⟨i,hi⟩) Nat.zero_lt_one).ne
    (add.trans card.symm)

end RF.FlatExact
end
