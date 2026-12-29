module

public import Cyc22FlatExactZeros
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

open scoped BigOperators Classical
noncomputable section
namespace RF.FlatExact

variable {E ι : Type*} [AddCommGroup E] [Module ℂ E]
variable [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι]

/-- Linear map sending a coefficient family to the corresponding sum of forms. -/
def sumForms (L : ι → Module.Dual ℂ E) : (ι → ℂ) →ₗ[ℂ] Module.Dual ℂ E where
  toFun a := ∑ i, a i • L i
  map_add' a b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- Submodule of coefficient families vanishing outside a given label set. -/
def onLabels (S : Finset ι) : Submodule ℂ (ι → ℂ) where
  carrier := {a | ∀ i, i ∉ S → a i = 0}
  zero_mem' := by intro i hi; rfl
  add_mem' := by
    intro a b ha hb i hi
    change a i + b i = 0
    rw [ha i hi,hb i hi,add_zero]
  smul_mem' c a ha := by
    intro i hi
    change c * a i = 0
    rw [ha i hi,mul_zero]

/-- Linear relations among the forms supported on the selected labels. -/
def Relations (L : ι → Module.Dual ℂ E) (S : Finset ι) :
    Submodule ℂ (ι → ℂ) :=
  onLabels S ⊓ LinearMap.ker (sumForms L)

omit [Fintype ι] in
private theorem single_on {S : Finset ι} {i : ι} (hi : i ∈ S) :
    Pi.single i (1 : ℂ) ∈ onLabels S := by
  intro j hj
  have ne : j ≠ i := fun e => hj (e.symm ▸ hi)
  simp [ne]

omit [FiniteDimensional ℂ E] in
private theorem single_sum (L : ι → Module.Dual ℂ E) (i : ι) :
    sumForms L (Pi.single i 1) = L i := by
  change (∑ j, (Pi.single i (1 : ℂ) : ι → ℂ) j • L j) = L i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

omit [FiniteDimensional ℂ E] in
private theorem supported_span (L : ι → Module.Dual ℂ E) (S : Finset ι) :
    incidentSpan L S ≤ LinearMap.range ((sumForms L).comp (onLabels S).subtype) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨Pi.single i.val 1,single_on i.property⟩,single_sum L i.val⟩

omit [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι] in
private theorem singleton_span (L : ι → Module.Dual ℂ E) (i : ι) :
    incidentSpan L {i} = Submodule.span ℂ {L i} := by
  unfold incidentSpan
  apply congrArg (Submodule.span ℂ)
  ext f
  constructor
  · rintro ⟨j,rfl⟩
    have eq : j.val = i := Finset.mem_singleton.mp j.property
    exact Set.mem_singleton_iff.mpr (congrArg L eq)
  · intro hf
    exact ⟨⟨i,Finset.mem_singleton_self i⟩,(Set.mem_singleton_iff.mp hf).symm⟩

omit [FiniteDimensional ℂ E] [Fintype ι] in
theorem insert_span (L : ι → Module.Dual ℂ E) (S : Finset ι) (i : ι) :
    incidentSpan L (insert i S) = incidentSpan L S ⊔ Submodule.span ℂ {L i} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rcases Finset.mem_insert.mp j.property with eq|old
    · exact Submodule.mem_sup_right (Submodule.subset_span
        (Set.mem_singleton_iff.mpr (congrArg L eq)))
    · exact Submodule.mem_sup_left (form_mem L old)
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact form_mem L (Finset.mem_insert_of_mem j.property)
    · apply Submodule.span_le.mpr
      intro f hf
      rw [Set.mem_singleton_iff.mp hf]
      exact form_mem L (Finset.mem_insert_self i S)

omit [Fintype ι] in
/-- The singleton/complement partition on the same labels would have
    additive rank if the distinguished form were a coloop. -/
theorem incident_mem_erase_of_connected
    (L : ι → Module.Dual ℂ E) (S : Finset ι) (two : 2 ≤ S.card)
    (connected : ¬ ∃ A B : Finset ι, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      A ∪ B = S ∧ Module.finrank ℂ (incidentSpan L S) =
        Module.finrank ℂ (incidentSpan L A) + Module.finrank ℂ (incidentSpan L B))
    {i : ι} (hi : i ∈ S) : L i ∈ incidentSpan L (S.erase i) := by
  by_contra outside
  have len : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hi
  have pos : 0 < (S.erase i).card := by
    rw [len]
    exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) two)
  have dj : Disjoint ({i} : Finset ι) (S.erase i) := by
    rw [Finset.disjoint_left]
    intro j one rest
    have e := Finset.mem_singleton.mp one
    subst j
    exact (Finset.mem_erase.mp rest).1 rfl
  have union : ({i} : Finset ι) ∪ S.erase i = S := by
    rw [Finset.singleton_union,Finset.insert_erase hi]
  apply connected
  refine ⟨{i},S.erase i,⟨i,Finset.mem_singleton_self i⟩,Finset.card_pos.mp pos,dj,union,?_⟩
  have whole : incidentSpan L S = incidentSpan L (S.erase i) ⊔ Submodule.span ℂ {L i} :=
    (congrArg (incidentSpan L) (Finset.insert_erase hi).symm).trans (insert_span L (S.erase i) i)
  have nz : L i ≠ 0 := fun z => outside (z.symm ▸ Submodule.zero_mem _)
  rw [whole, singleton_span, Submodule.finrank_sup_span_singleton outside,
    finrank_span_singleton nz,Nat.add_comm]

/-- Every original label of a connected restriction is nonzero in one
    dependency, and finite avoidance selects one relation for all of them. -/
theorem exists_exact_relation_of_connected
    (L : ι → Module.Dual ℂ E) (S : Finset ι) (two : 2 ≤ S.card)
    (connected : ¬ ∃ A B : Finset ι, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      A ∪ B = S ∧ Module.finrank ℂ (incidentSpan L S) =
        Module.finrank ℂ (incidentSpan L A) + Module.finrank ℂ (incidentSpan L B)) :
    ∃ a : ι → ℂ, (∑ i, a i • L i) = 0 ∧ ∀ i, a i ≠ 0 ↔ i ∈ S := by
  let K := Relations L S
  let f (i : ↥S) : K →ₗ[ℂ] ℂ := (LinearMap.proj i.val).comp K.subtype
  have active (i : ↥S) : f i ≠ 0 := by
    obtain ⟨a, ha⟩ := supported_span L (S.erase i.val)
      (incident_mem_erase_of_connected L S two connected i.property)
    change sumForms L a.val = L i.val at ha
    let b : ι → ℂ := Pi.single i.val 1 - a.val
    have old : a.val ∈ onLabels S := by
      intro j hj
      exact a.property j (fun m => hj (Finset.mem_erase.mp m).2)
    have bmem : b ∈ K := by
      refine ⟨(onLabels S).sub_mem (single_on i.property) old, ?_⟩
      change sumForms L b = 0
      rw [show b = Pi.single i.val 1 - a.val by rfl,map_sub,single_sum,ha,sub_self]
    have az : a.val i.val = 0 := a.property _ (by simp)
    have bi : b i.val = 1 := by simp [b,az]
    intro zero
    have vanish := congrArg (fun g : K →ₗ[ℂ] ℂ => g ⟨b,bmem⟩) zero
    exact one_ne_zero (bi.symm.trans vanish)
  obtain ⟨a,ha⟩ := RF.FiniteHyperplane.exists_forall_ne_zero f active
  refine ⟨a.val,a.property.2,?_⟩
  intro i
  refine ⟨fun ne => Classical.byContradiction (fun out => ne (a.property.1 i out)),?_⟩
  intro hi
  exact ha ⟨i,hi⟩

end RF.FlatExact
end
