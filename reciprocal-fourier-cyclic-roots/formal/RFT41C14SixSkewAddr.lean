module

public import RFT41C14SixOppCount

public section

/- The signed skew displacement is recovered from either three-set after removing the shared
key. The final bit distinguishes two different physical masks at the same displacement. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

/-- Indicator of the asymmetric configuration of two triples. -/
@[expose] def skewFee := accepts Six.Skew12

/-- Positions at the first two positive steps from the common residue. -/
def skewFront (h a : I) : Finset I := {place h a 1,place h a 2}
/-- Positions at minus three and minus one steps from the common residue. -/
def skewBack (h a : I) : Finset I := {place h a (-3),place h a (-1)}
/-- Construct the two asymmetric triples in the selected order. -/
def encodeSkew (p : SignedAddr) : Layers :=
  let x := insert p.1 (skewFront p.1 p.2.1)
  let y := insert p.1 (skewBack p.1 p.2.1)
  if p.2.2 then (x,y) else (y,x)

theorem skew_index : Six.Skew12 X Y ↔ codeHit live encodeSkew X Y := by
  constructor
  · rintro ⟨h,a,nz,d⟩
    rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨(h,a,true),nz,by simp [encodeSkew,skewFront,skewBack,place,sub_eq_add_neg]⟩
    · exact ⟨(h,a,false),nz,by simp [encodeSkew,skewFront,skewBack,place,sub_eq_add_neg]⟩
  · rintro ⟨⟨h,a,b⟩,nz,e⟩
    refine ⟨h,a,nz,?_⟩
    cases b
    · right
      simpa [encodeSkew,skewFront,skewBack,place,sub_eq_add_neg,eq_comm,and_comm] using e
    · left
      simpa [encodeSkew,skewFront,skewBack,place,sub_eq_add_neg,eq_comm] using e

theorem skew_data {h a : I} (nz : a≠0) :
    let x := insert h (skewFront h a)
    let y := insert h (skewBack h a)
    x.card=3 ∧ y.card=3 ∧ x ∩ y={h} ∧ total x=3*h+3*a ∧
    total y=3*h+3*a ∧ place h a 1 ∈ x ∧ place h a 1 ∉ y := by
  have z : place h a 0=h := by simp [place]
  have nx : h ∉ skewFront h a := by
    have r := place_ne h nz (by decide : (0:I)≠1)
    have s := place_ne h nz (by decide : (0:I)≠2)
    rw [z] at r s
    simp [skewFront,r,s]
  have ny : h ∉ skewBack h a := by
    have r := place_ne h nz (by decide : (0:I)≠ -3)
    have s := place_ne h nz (by decide : (0:I)≠ -1)
    rw [z] at r s
    simp [skewBack,r,s]
  have d : Disjoint (skewFront h a) (skewBack h a) := by
    refine Finset.disjoint_left.mpr ?_
    intro i h1 h2
    simp only [skewFront,skewBack,Finset.mem_insert,Finset.mem_singleton] at h1 h2
    rcases h1 with rfl|rfl <;> rcases h2 with e|e <;> exact place_ne h nz (by decide) e
  have f : place h a 1 ∈ skewFront h a := by simp [skewFront]
  refine ⟨?_,?_,one_key d,?_,?_,Finset.mem_insert.mpr (Or.inr f),?_⟩
  · rw [Finset.card_insert_of_notMem nx]
    exact congrArg (·+1) (place_pair h nz (by decide : (1:I)≠2))
  · rw [Finset.card_insert_of_notMem ny]
    exact congrArg (·+1) (place_pair h nz (by decide : (-3:I)≠ -1))
  · change (∑ x ∈ insert h (skewFront h a),x)=_
    rw [Finset.sum_insert nx]
    change h+total (skewFront h a)=_
    unfold skewFront
    rw [pair_total (place_ne h nz (by decide : (1:I)≠2)) rfl]
    unfold place
    ring
  · change (∑ x ∈ insert h (skewBack h a),x)=_
    rw [Finset.sum_insert ny]
    change h+total (skewBack h a)=_
    unfold skewBack
    rw [pair_total (place_ne h nz (by decide : (-3:I)≠ -1)) rfl]
    unfold place
    have mod7 : (7:I)*a=0 := by rw [show (7:I)=0 by decide,zero_mul]
    linear_combination -mod7
  · intro bad
    rcases Finset.mem_insert.mp bad with e|e
    · rw [e] at f
      exact nx f
    · exact Finset.disjoint_left.mp d f e

theorem skew_spec (p : SignedAddr) (ok : live p) :
    let x := (encodeSkew p).1
    let y := (encodeSkew p).2
    x.card=3 ∧ y.card=3 ∧ x ∩ y={p.1} ∧ total x=3*p.1+3*p.2.1 ∧
    decide (place p.1 p.2.1 1 ∈ x)=p.2.2 := by
  obtain ⟨h,a,b⟩ := p
  obtain ⟨cx,cy,e,tx,ty,yes,no⟩ := skew_data (h:=h) (a:=a) ok
  cases b
  · exact ⟨cy,cx,(Finset.inter_comm _ _).trans e,ty,by simp [encodeSkew,no]⟩
  · exact ⟨cx,cy,e,tx,by simp [encodeSkew,yes]⟩

/-- Extract the common residue, step and orientation of the asymmetric triples. -/
def readSkew (p : Layers) : SignedAddr :=
  let h := total (p.1 ∩ p.2)
  let a := 5*(total p.1-3*h)
  (h,a,decide (place h a 1 ∈ p.1))

theorem roundSkew (p : SignedAddr) (ok : live p) : readSkew (encodeSkew p)=p := by
  obtain ⟨_,_,e,t,b⟩ := skew_spec p ok
  have h : total {p.1}=p.1 := by simp [total]
  have a : 5*(3*p.1+3*p.2.1-3*p.1)=p.2.1 := by
    rw [add_sub_cancel_left,← mul_assoc,show (5:I)*3=1 by decide,one_mul]
  unfold readSkew
  simp only [e,h,t,a,b]

theorem countSkew : bill 3 3 skewFee=84 := by
  have sizes (a : SignedAddr) (p : live a) :
      (encodeSkew a).1.card=3 ∧ (encodeSkew a).2.card=3 :=
    ⟨(skew_spec a p).1,(skew_spec a p).2.1⟩
  have inj (a b : SignedAddr) (p : live a) (r : live b) (eq : encodeSkew a=encodeSkew b) :
      a=b := by rw [← roundSkew a p,← roundSkew b r,eq]
  have e : Six.Skew12=codeHit live encodeSkew := funext fun _ => funext fun _ => propext skew_index
  rw [bill,skewFee,e,code_mass live encodeSkew sizes inj,live_count]
  norm_num

theorem skew_share (s : Six.Skew12 X Y) : (X ∩ Y).card=1 ∧ ¬Six.Opposite12 X Y := by
  obtain ⟨p,ok,eq⟩ := skew_index.mp s
  obtain ⟨_,_,hit,t,_⟩ := skew_spec p ok
  rw [eq] at hit t
  change X ∩ Y={p.1} at hit
  change total X=3*p.1+3*p.2.1 at t
  refine ⟨by rw [hit,Finset.card_singleton],?_⟩
  rintro ⟨h,e,sx,_⟩
  change total X=3*h at sx
  have z : h=p.1 := by
    have v := congrArg total (e.symm.trans hit)
    simpa [total] using v
  rw [z] at sx
  have e3 : 3*p.2.1=0 := by linear_combination t.symm+sx
  apply ok
  rw [← one_mul p.2.1,← show (5:I)*3=1 by decide,mul_assoc,e3,mul_zero]

end RF.T41.Fourteen.Rows.SixTally
