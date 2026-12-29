module

public import RFT41C14SixTargets

public section

/- The two short keys prescribe a disjoint omitted dyad. The remaining omitted point ranges over
exactly three keys. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

theorem extensions (D : Finset I) (d : D.card=2) (n : N.card=2)
    (apart : Disjoint D N) :
    (∑ M : Finset I,tag (M.card=4 ∧ N ⊆ M ∧ D ⊆ Mᶜ))=3 := by
  let T := (D ∪ N)ᶜ
  have count : T.card=3 := by
    rw [show T=(D ∪ N)ᶜ from rfl,Finset.card_compl,
      Finset.card_union_of_disjoint apart,d,n,show Fintype.card I=7 by decide]
  have price := tag_mem T
  rw [count] at price
  have amount : (∑ i : I,tag (i ∈ T))=3 := by simpa using price
  rw [← amount]
  apply tag_bijection (fun M : Finset I => M.card=4 ∧ N ⊆ M ∧ D ⊆ Mᶜ)
    (fun i => i ∈ T) (fun M => total (Mᶜ \ D)) (fun i => (insert i D)ᶜ)
  · rintro M ⟨m,sub,inc⟩
    have r : (Mᶜ \ D).card=1 := by
      rw [Finset.card_sdiff_of_subset inc,Finset.card_compl,
        show Fintype.card I=7 by decide,m,d]
    obtain ⟨i,e⟩ := singleton r
    have mem : i ∈ Mᶜ \ D := by rw [e]; simp
    have h := Finset.mem_sdiff.mp mem
    have out : i ∉ N := fun hit => Finset.mem_compl.mp h.1 (sub hit)
    have join : insert i D=Mᶜ := by
      ext x
      have z : x=i ↔ x ∈ Mᶜ ∧ x ∉ D := by
        rw [← Finset.mem_sdiff, e,Finset.mem_singleton]
      have a : x ∈ D → x ∈ Mᶜ := fun k => inc k
      rw [Finset.mem_insert,z]
      tauto
    rw [e,show total {i}=i by simp [total],join,compl_compl]
    exact ⟨Finset.mem_compl.mpr (by simp [h.2,out]),rfl⟩
  · intro i p
    have bad := Finset.mem_compl.mp (show i ∈ (D ∪ N)ᶜ from p)
    have no : i ∉ D := fun a => bad (Finset.mem_union.mpr (.inl a))
    have st : i ∉ N := fun a => bad (Finset.mem_union.mpr (.inr a))
    have e : insert i D \ D=({i}:Finset I) := by
      ext x
      have h : x=i → x ∉ D := by rintro rfl; exact no
      rw [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
      tauto
    rw [compl_compl,e,show total {i}=i by simp [total]]
    refine ⟨⟨?_,?_,fun x h => Finset.mem_insert.mpr (.inr h)⟩,rfl⟩
    · rw [Finset.card_compl,Finset.card_insert_of_notMem no,d,
        show Fintype.card I=7 by decide]
    · intro x hx
      apply Finset.mem_compl.mpr
      intro hit
      rcases Finset.mem_insert.mp hit with h|h
      · exact st (h ▸ hx)
      · exact Finset.disjoint_left.mp apart h hx

theorem count02 : bill 4 2 (accepts from02)=126 := by
  have per (N : Finset I) :
      (∑ M : Finset I, tag (M.card=4 ∧ N.card=2)*accepts from02 M N)=
        3*tag (N.card=2) := by
    by_cases n : N.card=2
    · have cell (M : Finset I) :
          tag (M.card=4 ∧ N.card=2)*accepts from02 M N =
            tag (M.card=4 ∧ N ⊆ M ∧ Seven.spread true N ⊆ Mᶜ) := by
        rw [accepts,← tag_and,from02]
        exact same_tag (by tauto)
      simp_rw [cell]
      rw [extensions _ (span_size true n) n (span_clear true n),tag,ite_eq_left n,mul_one]
    · simp [tag,n]
  rw [bill,keyMass,Finset.sum_comm]
  simp_rw [per]
  rw [← Finset.mul_sum,size_sum]
  norm_num [Nat.choose]

end RF.T41.Fourteen.Rows.SixTally
