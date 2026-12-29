module

public import BHP3PivotErase

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/- Insert one original equation, with the same coefficients and
free set for all scalar embeddings. Zero new rows cost no freedom. -/
namespace BHP3Rect.Pivot

variable {R I K : Type} [Fintype I] [DecidableEq I] [Field K]

/-- Free coordinates parameterize exactly the selected row kernel after any field extension. -/
@[expose] def Charts (M : R → I → K) (r : Finset R) (s : Finset I) (E : I → I → K) : Prop :=
  Free s E ∧
  ∀ (L : Type) [Field L] (σ : K →+* L) (x : I → L),
    (∀ j ∈ r, dot σ (M j) x = 0) ↔ expand σ s E x = x

variable {M : R → I → K} {r : Finset R} {s : Finset I} {E : I → I → K}

private theorem insert_iff [DecidableEq R] {L : Type} [Field L] (h : Charts M r s E)
    (j : R) (σ : K →+* L) (x : I → L) :
    (∀ k ∈ insert j r, dot σ (M k) x = 0) ↔
      (∑ i ∈ s, σ (test (M j) E i) * x i) = 0 ∧ expand σ s E x = x := by
  rw [Finset.forall_mem_insert,h.2 L σ x]
  have eq (e : expand σ s E x = x) :
      dot σ (M j) x = ∑ i ∈ s, σ (test (M j) E i) * x i := by
    have q := test_expand σ s E (M j) x
    rw [e] at q
    exact q
  exact ⟨fun g => ⟨(eq g.2).symm.trans g.1,g.2⟩,
    fun g => ⟨(eq g.2).trans g.1,g.2⟩⟩

theorem chart_step [DecidableEq R] (h : Charts M r s E) (j : R) :
    ∃ s' E', Charts M (insert j r) s' E' := by
  classical
  by_cases hp : ∃ p ∈ s, test (M j) E p ≠ 0
  · obtain ⟨p,hs,hn⟩ := hp
    refine ⟨s.erase p,trim E (test (M j) E) p,trim_free h.1 hs _,?_⟩
    intro L _ σ x
    exact (insert_iff h j σ x).trans (trim_old σ h.1 hs hn x).symm
  · refine ⟨s,E,h.1,?_⟩
    intro L _ σ x
    have hz : (∑ i ∈ s, σ (test (M j) E i) * x i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have he : test (M j) E i = 0 := by
        by_contra ne
        exact hp ⟨i,hi,ne⟩
      rw [he,map_zero,zero_mul]
    rw [insert_iff h j σ x]
    exact ⟨And.right,fun e => ⟨hz,e⟩⟩

theorem chart (M : R → I → K) (r : Finset R) : ∃ s E, Charts M r s E := by
  classical
  induction r using Finset.induction_on with
  | empty =>
      let E₀ : I → I → K := fun i j => if i = j then 1 else 0
      have h : Free Finset.univ E₀ := fun _ _ _ _ => rfl
      refine ⟨Finset.univ,E₀,h,?_⟩
      intro L _ σ x
      constructor
      · intro _
        exact funext (fun i => free_read h σ x (Finset.mem_univ i))
      · simp
  | @insert j r _ ih =>
      obtain ⟨s,E,h⟩ := ih
      exact chart_step h j

end BHP3Rect.Pivot
