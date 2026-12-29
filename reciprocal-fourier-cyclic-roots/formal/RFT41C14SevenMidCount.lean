module

public import RFT41C14SevenSides

public section

/- Use the exact disjoint rank predicates to price original labelled 4+3 rows against 5+2
columns. Physical parity is summed only after the per-bit incidence identities. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

theorem tag_union {A B : Prop} (h : A → B → False) :
    tag (A ∨ B)=tag A+tag B := by
  by_cases a : A
  · have no : ¬B := h a
    simp [tag,a,no]
  · simp [tag,a]

theorem active_price (y3 : Y.card=3) (X M N : Finset I) :
    tag (Active X Y M N) =
      tag (nest X Y)*tag (allKeys M N)+
      tag (apart X Y)*tag (Matched M N)+
      tag (ShortArm 2 X Y)*tag (LongArm true M N)+
      tag (ShortArm (-1) X Y)*tag (LongArm false M N) := by
  have out : apart X Y → (X ∩ Y).card=0 :=
    fun a => (overlap_zero X Y).mpr a.1
  have dn : nest X Y → (apart X Y ∧ Matched M N ∨ OneProfile X Y M N) → False := by
    intro sub d
    have h := (common_full X Y).mpr sub
    rcases d with ⟨p,_⟩|p
    · have z := out p
      omega
    · have z := one_overlap p
      omega
  have dp : apart X Y ∧ Matched M N → OneProfile X Y M N → False := by
    rintro ⟨a,_⟩ b
    have z := out a
    have o := one_overlap b
    omega
  have ds : ShortArm 2 X Y ∧ LongArm true M N →
      ShortArm (-1) X Y ∧ LongArm false M N → False := fun a b => arm_separate a.1 b.1
  have bill : tag (allKeys M N)=1 := by simp [tag,allKeys]
  change tag (nest X Y ∨ apart X Y ∧ Matched M N ∨ OneProfile X Y M N)=_
  rw [tag_union dn,tag_union dp,OneProfile,tag_union ds,
    tag_and (apart X Y) (Matched M N),tag_and (ShortArm 2 X Y) (LongArm true M N),
    tag_and (ShortArm (-1) X Y) (LongArm false M N),bill]
  ring

/-- Defect for a four-three split against a five-two split of the specified parities. -/
def midBit (q : ℂ) (r k : Bool) (U V : Side) : ℤ :=
  if FourThree r U ∧ FiveTwo k V then (defect (actual q) (U,V):ℤ) else 0

theorem mid_split (hq : IsPrimitiveRoot q 14) (r k : Bool) (U V : Side) :
    midBit q r k U V =
    entry r nest U * exitKey k allKeys V +
    entry r apart U * exitKey k Matched V +
    entry r (ShortArm 2) U * exitKey k (LongArm true) V +
    entry r (ShortArm (-1)) U * exitKey k (LongArm false) V := by
  by_cases a : FourThree r U
  · by_cases b : FiveTwo k V
    · have price : (defect (actual q) (U,V):ℤ) =
        tag (Active (keys U r) (keys U (!r)) (keys V k) (keys V (!k))) := by
        change ((min U.card V.card-actual q (U,V):ℕ):ℤ)=_
        rw [card_43 a,card_52 b,middle_rank hq a b]
        unfold tag
        split_ifs <;> norm_num
      rw [midBit,ite_eq_left ⟨a,b⟩,price]
      simp only [entry,exitKey,a,b,true_and]
      exact active_price (Y:=keys U (!r)) (by rw [keys_card,a.2]) _ _ _
    · simp [midBit,exitKey,b,tag]
  · simp [midBit,entry,a,tag]

theorem mid_bit_count (hq : IsPrimitiveRoot q 14) (r k : Bool) :
    (∑ p : Masks, midBit q r k p.1 p.2)=64092 := by
  simp_rw [mid_split hq]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    outer_sum (entry r nest) (exitKey k allKeys),
    outer_sum (entry r apart) (exitKey k Matched),
    outer_sum (entry r (ShortArm 2)) (exitKey k (LongArm true)),
    outer_sum (entry r (ShortArm (-1))) (exitKey k (LongArm false)),
    nest_sum,all_sum,apart_sum,matched_sum,one_row_sum r (t:=2) (Or.inl rfl),one_col_sum,
    one_row_sum r (t:= -1) (Or.inr rfl),one_col_sum]
  norm_num

theorem mid_bits (q : ℂ) (U V : Side) :
    midCell q U V = midBit q false false U V + midBit q false true U V +
      midBit q true false U V + midBit q true true U V := by
  have a := width_eq U
  have b := width_eq V
  unfold midCell Between Shape small midBit FourThree FiveTwo
  simp only [show (!true)=false from rfl,show (!false)=true from rfl]
  split_ifs <;> omega

theorem mid_count (hq : IsPrimitiveRoot q 14) : directed q midCell=256368 := by
  unfold directed
  simp_rw [mid_bits]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    mid_bit_count hq,mid_bit_count hq,mid_bit_count hq,mid_bit_count hq]
  norm_num

end RF.T41.Fourteen.Rows.Seven
