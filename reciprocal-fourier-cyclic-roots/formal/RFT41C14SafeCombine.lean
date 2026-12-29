module

public import RFT41C14SafeBlock

public section

/- A missing complex full support forces one particular coordinate
   to vanish on the entire restricted vector space. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Support
open scoped Classical
open Minor

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem high (T : Finset ℂ) : ∃ n : ℕ, ∀ k ≥ n, (k:ℂ) ∉ T := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0,fun _ _ => by simp⟩
  | @insert a T _ ih =>
    obtain ⟨n,hn⟩ := ih
    by_cases ex : ∃ m : ℕ, (m:ℂ) = a
    · obtain ⟨m,rfl⟩ := ex
      refine ⟨n+m+1,?_⟩
      intro k hk h
      rcases Finset.mem_insert.mp h with eq | mem
      · have j : k = m := by exact_mod_cast eq
        omega
      · exact hn k (by omega) mem
    · refine ⟨n,?_⟩
      intro k hk h
      rcases Finset.mem_insert.mp h with eq | mem
      · exact ex ⟨k,eq⟩
      · exact hn k hk mem

variable {V : Submodule ℂ (ι → ℂ)} {H : Finset ι}

omit [Fintype ι] in
theorem combine (each : ∀ i ∈ H, ∃ v : V, v.val i ≠ 0 ∧
    ∀ j ∉ H, v.val j = 0) : Full V H := by
  have go (T : Finset ι) (sub : T ⊆ H) :
      ∃ v : V, (∀ i ∈ T, v.val i ≠ 0) ∧ ∀ i ∉ H, v.val i = 0 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0,fun _ h => (by simp at h),fun _ _ => rfl⟩
    | @insert i T _ ih =>
      obtain ⟨a,ha,za⟩ := ih (fun _ h => sub (Finset.mem_insert.mpr (Or.inr h)))
      obtain ⟨b,hb,zb⟩ := each i (sub (Finset.mem_insert_self _ _))
      let f (j : ι) := -a.val j / b.val j
      obtain ⟨n,hn⟩ := high ((insert i T).image f)
      refine ⟨a + (n:ℂ) • b,?_,?_⟩
      · intro j hj h
        change a.val j + (n:ℂ) * b.val j = 0 at h
        by_cases z : b.val j = 0
        · rw [z,mul_zero,add_zero] at h
          rcases Finset.mem_insert.mp hj with eq | mem
          · subst j
            exact hb z
          · exact ha j mem h
        · apply hn n le_rfl
          refine Finset.mem_image.mpr ⟨j,hj,?_⟩
          change -a.val j / b.val j = (n:ℂ)
          apply Eq.symm
          apply (eq_div_iff z).mpr
          rw [← zero_sub]
          exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)
      · intro j hj
        change a.val j + (n:ℂ) * b.val j = 0
        rw [za j hj,zb j hj,mul_zero,add_zero]
  obtain ⟨v,h,z⟩ := go H (fun _ a => a)
  refine ⟨v,fun i => ⟨?_,h i⟩⟩
  exact fun ne => Classical.byContradiction fun nh => ne (z i nh)

omit [Fintype ι] in
theorem missing (no : ¬ Full V H) :
    ∃ i ∈ H, ∀ v : V, (∀ j ∉ H, v.val j = 0) → v.val i = 0 := by
  by_contra bad
  apply no
  apply combine
  intro i hi
  by_contra fail
  apply bad
  exact ⟨i,hi,fun v h => Classical.byContradiction fun nz => fail ⟨v,nz,h⟩⟩

end Deletion.Support
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
