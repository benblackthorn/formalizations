module

public import RFT41C14SevenIncidence

public section

/- Both physical row-bit placements enter separately. The four complementary sizes at the fixed
bit false carry a clipped weight. A repeated third key therefore contributes a second loss. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

/-- Excess overlap count for a seven-set with smaller layer of size two or three. -/
def rowBill (U : Side) :=
  tag (Shape 2 U ∨ Shape 3 U)*clipped (keys U false) (keys U true)
/-- Indicator of a seven-set with one label in its smaller layer. -/
def colBill (V : Side) := tag (Shape 1 V)

theorem bill_eq (hq : IsPrimitiveRoot q 14) (U V : Side) :
    singleCell q U V=rowBill U*colBill V := by
  by_cases w : Outside U V
  · obtain ⟨p,c⟩ := w
    have outside : Outside U V := ⟨p,c⟩
    have a := width_eq U
    have sizes : U.card=7 ∧ 0<width U true ∧ width U true<7 := by
      unfold Shape small at p
      omega
    have loss : (defect (actual q) (U,V):ℤ) = clipped (keys U false) (keys U true) := by
      have form : actual q (U,V)=7-((keys U false ∩ keys U true).card-1) := by
        rcases (shape_one V).mp c with b|b
        · exact lone_rank hq false false sizes.1 sizes.2.1 sizes.2.2 b
        · exact lone_rank hq false true sizes.1 sizes.2.1 sizes.2.2 b
      have u := Finset.card_union_add_card_inter (keys U false) (keys U true)
      rw [keys_card,keys_card] at u
      change ((min U.card V.card-actual q (U,V):ℕ):ℤ)=_
      unfold clipped
      rw [sizes.1,c.1,form]
      omega
    simp only [singleCell,ite_eq_left outside,loss,rowBill,colBill,tag,ite_eq_left p,ite_eq_left c,
      one_mul,mul_one]
  · rw [singleCell,ite_eq_right w]
    by_cases p : Shape 2 U ∨ Shape 3 U
    · have nc : ¬Shape 1 V := fun a => w ⟨p,a⟩
      simp [colBill,tag,nc]
    · simp [rowBill,tag,p]

theorem col_bill : (∑ V : Side, colBill V)=98 := by
  have split (V : Side) : colBill V=wide 7 false V + wide 7 true V := by
    have sum := width_eq V
    unfold colBill wide tag Shape small Wing
    simp only [show (!true)=false from rfl, show (!false)=true from rfl]
    split_ifs <;> omega
  simp_rw [split]
  rw [Finset.sum_add_distrib,wide_count (by decide : 4 ≤ 7),wide_count (by decide : 4 ≤ 7)]
  norm_num [Nat.choose]

private theorem split_row (X Y : Finset I) :
    rowBill (glue false X Y) =
      tag (X.card=2 ∧ Y.card=5)*clipped X Y +
      tag (X.card=3 ∧ Y.card=4)*clipped X Y +
      tag (X.card=4 ∧ Y.card=3)*clipped X Y +
      tag (X.card=5 ∧ Y.card=2)*clipped X Y := by
  have e : keys (glue false X Y) true=Y := glue_other false X Y
  have h : width (glue false X Y) true=Y.card := (width_glue false X Y).2
  rw [rowBill,glue_bit,e,← add_mul,← add_mul,← add_mul]
  congr 1
  unfold tag Shape small
  rw [glue_sum,(width_glue false X Y).1,h]
  split_ifs <;> omega

theorem row_bill : (∑ U : Side, rowBill U)=2240 := by
  rw [via_sides false]
  simp_rw [split_row,Finset.sum_add_distrib]
  rw [row_clip 2 5 (by decide) (by decide),row_clip 3 4 (by decide) (by decide),
    row_clip 4 3 (by decide) (by decide),row_clip 5 2 (by decide) (by decide)]
  norm_num [Nat.choose]

theorem single_count (hq : IsPrimitiveRoot q 14) : directed q singleCell=219520 := by
  unfold directed
  simp_rw [bill_eq hq]
  rw [outer_sum rowBill colBill,row_bill,col_bill]
  norm_num

end RF.T41.Fourteen.Rows.Seven
