module

public import RFT21IntervalTagsInterface
public import RFT21CapBaseInterface
public import RFT21MinorRowsInterface

public section

/- Passing the same rank offsets to either surviving subtype. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Interval
open Minor Cap
open scoped BigOperators Classical

variable {Ω ι : Type} [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
variable {ρ : Finset Ω → ℕ} {A S : Finset Ω}
variable {V : Submodule ℂ (ι → ℂ)} {t : ι → Ω}

omit [Fintype ι] [DecidableEq ι] in
theorem delete_match (h : Match ρ A S t V) (e : ι) :
    Match ρ A (S.erase (t e)) (trim e t) (deleted e V) := by
  refine ⟨thin h.labels e,?_⟩
  intro J hJ i
  change ρ (insert (t i.val) (A ∪ J)) = ρ (A ∪ J) ↔ _
  rw [h.flat J (old_subset hJ) i.val]
  constructor
  · intro z u hu
    obtain ⟨v,hv⟩ : ∃ v : V, trim e v.val = u.val := u.property
    rw [← hv] at hu ⊢
    exact z v ((old_test hJ _).mpr hu)
  · intro z v hv
    exact z ⟨trim e v.val,restricted_mem v⟩ ((old_test hJ _).mp hv)

theorem contract_match (h : Match ρ A S t V) (e : ι) :
    Match ρ (insert (t e) A) (S.erase (t e)) (trim e t) (contracted e V) := by
  refine ⟨thin h.labels e,?_⟩
  intro J hJ i
  have eq : insert (t e) A ∪ J = A ∪ insert (t e) J := by rw [add_right,add_left]
  change ρ (insert (t i.val) (insert (t e) A ∪ J)) = ρ (insert (t e) A ∪ J) ↔ _
  rw [eq,h.flat _ (insert_test e h.labels J hJ) i.val]
  constructor
  · intro z u hu
    let v : V := ⟨place e 0 u.val,contract_mem.mp u.property⟩
    have back : trim e v.val = u.val := funext (stayed e 0 u.val)
    have match_v : holds t (insert (t e) J) v.val := by
      rw [add_test hJ v.val h.labels,back]
      exact ⟨placed e 0 u.val,hu⟩
    exact (congrFun back i).symm.trans (z v match_v)
  · intro z v hv
    obtain ⟨at_e,at_k⟩ := (add_test hJ v.val h.labels).mp hv
    have eqv : place e 0 (trim e v.val) = v.val :=
      determine e ((placed _ _ _).trans at_e.symm) (fun k => stayed e _ _ k)
    have mem : trim e v.val ∈ contracted e V := by
      rw [contract_mem,eqv]
      exact v.property
    exact z ⟨_,mem⟩ at_k

omit [Fintype ι] [DecidableEq ι] in
theorem bottom (h : Match ρ A S t V) (e : ι) :
    ρ (insert (t e) A) = ρ A ↔ ∀ v : V, v.val e = 0 := by
  have a := h.flat ∅ (Finset.empty_subset _) e
  rw [Finset.union_empty] at a
  rw [a]
  exact ⟨fun k v => k v (fun i hi => by simp at hi),fun k v _ => k v⟩

omit [Fintype ι] in
theorem top (h : Match ρ A S t V) (e : ι) :
    ρ (insert (t e) (A ∪ S.erase (t e))) = ρ (A ∪ S.erase (t e)) ↔
      spike e ∉ V := by
  have stays : S.erase (t e) ⊆ S := fun _ hi => (Finset.mem_erase.mp hi).2
  rw [h.flat _ stays e]
  constructor
  · intro all mem
    have h0 : holds t (S.erase (t e)) (spike e) := by
      intro i hi
      have ne := (Finset.mem_erase.mp hi).1
      exact ite_eq_right (fun eq => ne (congrArg t eq))
    have bad := all ⟨_,mem⟩ h0
    exact one_ne_zero ((show spike e e = 1 from ite_eq_left rfl).symm.trans bad)
  · intro miss v hv
    by_contra nz
    apply miss
    have eq : spike e = (v.val e)⁻¹ • v.val := by
      funext i
      by_cases he : i = e
      · subst i
        exact (show spike e e = 1 from ite_eq_left rfl).trans (inv_mul_cancel₀ nz).symm
      · have hi : t i ∈ S.erase (t e) :=
          Finset.mem_erase.mpr ⟨fun q => he (h.labels.inj q),h.labels.member i⟩
        simp [spike,Cap.pulse,he,hv i hi]
    rw [eq]
    exact V.smul_mem _ v.property

end Deletion.Interval
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
