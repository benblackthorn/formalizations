module

public import RFT41C14SixAddress

public section

/- The sole short target outside the long layer is encoded by a signed displacement. Its two
choices come from the actual missing point, not an ordering of the other omitted dyad. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

/-- Endpoint at relative position three or minus one. -/
@[expose] def tip (c s : I) (b : Bool) : I := place c s (if b then 3 else -1)
/-- Pair of residues at relative positions five and minus five. -/
@[expose] def rest (c s : I) : Finset I := {place c s 5, place c s (-5)}
/-- Layer pair encoded by the centre, signed step and endpoint choice. -/
@[expose] def encode01 (a : SignedAddr) : Layers :=
  let c := a.1
  let s := a.2.1
  let i := tip c s a.2.2
  ((insert i (rest c s))ᶜ,{i,c+s})
/-- Layer pair obtained from an address with nonzero step. -/
@[expose] def from01 : Finset I → Finset I → Prop := codeHit live encode01

theorem rest_pair (c s : I) : rest c s={c+5*s,c-5*s} := by
  simp only [rest,place,neg_mul,sub_eq_add_neg]

theorem tip_eq (c s : I) (b : Bool) :
    tip c s b=if b then c+3*s else c-s := by
  cases b <;> simp [tip,place,sub_eq_add_neg]

private theorem carve01 {D : Finset I} {i n : I} (ne : i≠n)
    (a : i ∉ D) (b : n ∉ D) :
    (insert i D)ᶜ ∩ {i,n}={n} ∧
    insert i D ∩ {i,n}={i} ∧ insert i D \ {i,n}=D := by
  have ee (z : I) : z=i → z ∉ D := by rintro rfl; exact a
  have ff (z : I) : z=n → z ∉ D := by rintro rfl; exact b
  refine ⟨?_,?_,?_⟩
  · ext z
    have e : z=i → z≠n := fun p q => ne (p.symm.trans q)
    have f := ff z
    simp only [Finset.mem_inter,Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton]
    tauto
  · ext z
    have f := ff z
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    tauto
  · ext z
    have e := ee z
    have f := ff z
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    tauto

theorem details01 {c s : I} (b : Bool) (nz : s≠0) :
    let p := encode01 (c,s,b)
    p.1.card=4 ∧ p.2.card=2 ∧ p.1 ∩ p.2={c+s} ∧
    p.1ᶜ ∩ p.2={tip c s b} ∧ mid (p.1ᶜ \ p.2)=c := by
  have a : tip c s b ∉ rest c s := by
    have x := place_ne c nz (show (if b then (3:I) else -1)≠5 by cases b <;> decide)
    have y := place_ne c nz (show (if b then (3:I) else -1)≠ -5 by cases b <;> decide)
    simp [tip,rest,x,y]
  have e : place c s 1=c+s := by rw [place,one_mul]
  have h : c+s ∉ rest c s := by
    rw [← e]
    simp [rest,place_ne c nz (by decide : (1:I)≠5),place_ne c nz (by decide : (1:I)≠ -5)]
  have ne : tip c s b ≠ c+s := by
    rw [← e]
    exact place_ne c nz (show (if b then (3:I) else -1) ≠ 1 by cases b <;> decide)
  have size : (rest c s).card=2 := place_pair c nz (by decide : (5:I)≠ -5)
  obtain ⟨left,right,off⟩ := carve01 ne a h
  dsimp only [encode01]
  rw [compl_compl]
  refine ⟨?_,Finset.card_eq_two.mpr ⟨_,_,ne,rfl⟩,left,right,?_⟩
  · rw [Finset.card_compl,Finset.card_insert_of_notMem a,size,
        show Fintype.card I=7 by decide]
  · rw [off]
    exact mid_shift size (rest_pair c s)

/-- Recover the centre, step and endpoint choice from the layers. -/
def read01 (p : Layers) : SignedAddr :=
  let c := mid (p.1ᶜ \ p.2)
  let s := total (p.1 ∩ p.2)-c
  (c,s,decide (total (p.1ᶜ ∩ p.2)=c+3*s))

theorem round01 (a : SignedAddr) (nz : live a) : read01 (encode01 a)=a := by
  obtain ⟨c,s,b⟩ := a
  change s ≠ 0 at nz
  obtain ⟨_,_,e,f,g⟩ := details01 (c:=c) b nz
  unfold read01
  have one (x : I) : total {x}=x := by simp [total]
  simp only [e,f,g,one,show c+s-c=s by ring]
  have nt : c-s≠c+3*s := by
    have neq := place_ne c nz (show (-1:I)≠3 by decide)
    simpa [place,sub_eq_add_neg] using neq
  cases b <;> simp [tip_eq,nt]

theorem count01 : bill 4 2 (accepts from01)=168 := by
  have sizes (a : SignedAddr) (nz : live a) :
      (encode01 a).1.card=4 ∧ (encode01 a).2.card=2 := by
    obtain ⟨c,s,b⟩ := a
    have h := details01 (c:=c) (s:=s) b nz
    exact ⟨h.1,h.2.1⟩
  have inj (a b : SignedAddr) (p : live a) (r : live b) (eq : encode01 a=encode01 b) :
      a=b := by rw [← round01 a p,← round01 b r,eq]
  rw [bill,from01,code_mass live encode01 sizes inj,live_count]
  norm_num

end RF.T41.Fourteen.Rows.SixTally
