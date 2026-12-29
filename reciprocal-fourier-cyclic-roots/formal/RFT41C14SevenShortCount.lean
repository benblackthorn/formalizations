module

public import RFT41C14SevenShortRows

public section

/- Two-sided inverse for each of the two one-overlap short-row addresses. Only the ordered pair
(h,e) is counted; no choice of ordering of the other two row keys. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

variable {t h e : I}

theorem construct_short (ok : t=2 ∨ t= -1) (eh : e≠h) :
    ShortOK t (buildShort t (h,e)) ∧ readShort (buildShort t (h,e))=(h,e) := by
  let i := slot h e t
  let j := slot h e 4
  let D : Finset I := {i,j}
  let X := (insert h D)ᶜ
  let Y := insert e D
  have a : offset h e i=t := slot_offset eh t
  have b : offset h e j=4 := slot_offset eh 4
  have good : t≠0 ∧ t≠1 ∧ t≠4 := by rcases ok with rfl|rfl <;> decide
  have ij : i≠j := fun g => good.2.2 (a.symm.trans ((congrArg (offset h e) g).trans b))
  have hz : offset h e h=0 := by simpa [slot] using slot_offset eh 0
  have ez : offset h e e=1 := by
    exact (congrArg (offset h e) (show e=slot h e 1 by unfold slot; ring)).trans
      (slot_offset eh 1)
  have hd : h ∉ D := by
    intro mem
    rcases Finset.mem_insert.mp mem with c|c
    · exact good.1 (a.symm.trans ((congrArg (offset h e) c.symm).trans hz))
    · exact (by decide : (4:I)≠0)
        (b.symm.trans ((congrArg (offset h e) (Finset.mem_singleton.mp c).symm).trans hz))
  have ed : e ∉ D := by
    intro mem
    rcases Finset.mem_insert.mp mem with c|c
    · exact good.2.1 (a.symm.trans ((congrArg (offset h e) c.symm).trans ez))
    · exact (by decide : (4:I)≠1)
        (b.symm.trans ((congrArg (offset h e) (Finset.mem_singleton.mp c).symm).trans ez))
  have single : Single X Y h e i j := by
    refine ⟨?_,?_,Finset.erase_insert ed,ij⟩
    · ext m
      have p : m=h → m ∉ D := fun g => g.symm ▸ hd
      have q : m=h → m≠e := fun g z => eh (z.symm.trans g)
      simp only [X,Y,Finset.mem_compl,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      tauto
    · ext m
      have p : m=e → m ∉ D := fun g => g.symm ▸ ed
      have q : m=e → m≠h := fun g z => eh (g.symm.trans z)
      simp only [X,Y,Finset.mem_compl,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      tauto
  have card : D.card=2 := Finset.card_eq_two.mpr ⟨i,j,ij,rfl⟩
  have x4 : X.card=4 := by
    unfold X
    rw [Finset.card_compl,Finset.card_insert_of_notMem hd,card,show Fintype.card I=7 by decide]
  have y3 : Y.card=3 := by rw [show Y=insert e D from rfl,Finset.card_insert_of_notMem ed,card]
  exact ⟨⟨x4,y3,h,e,i,j,single,Or.inl ⟨a,b⟩⟩,single.read⟩

theorem short_count (ok : t=2 ∨ t= -1) :
    (∑ X : Finset I, ∑ Y : Finset I, tag (X.card=4 ∧ Y.card=3 ∧ ShortArm t X Y))=42 := by
  have b := tag_bijection (ShortOK t) (fun p : I × I => p.2≠p.1)
    readShort (buildShort t)
    (fun p a => recover_short a.2.2)
    (by rintro ⟨h,e⟩ ne; exact construct_short ok ne)
  have six (h : I) : (∑ e : I, tag (e≠h))=6 := by
    have eq (e : I) : tag (e≠h)=tag (e ∈ (Finset.univ : Finset I).erase h) :=
      same_tag (by simp)
    simp_rw [eq]
    rw [tag_mem,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      show Fintype.card I=7 by decide]
    norm_num
  change (∑ p : Finset I × Finset I, tag (ShortOK t p))=∑ v : I × I, tag (v.2≠v.1) at b
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at b
  change (∑ X : Finset I, ∑ Y : Finset I, tag (X.card=4 ∧ Y.card=3 ∧ ShortArm t X Y))=
    ∑ h : I, ∑ e : I, tag (e≠h) at b
  rw [b]
  simp_rw [six]
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card I=7 by decide,nsmul_eq_mul]
  norm_num

end RF.T41.Fourteen.Rows.Seven
