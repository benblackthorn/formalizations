module

public import RFT41C14FiveTriple

public section

/- Incidences for (4,1) rows versus (3,3) columns. Keep the first target bit false; the ordered
second triple is uniquely recovered on either branch. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Five
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four
open scoped Classical

variable {q : ℂ} {t : ℕ}

/-- Indicator of two triples with identical residue sets. -/
def coincident (V : Side) := tag (DoubleTriple V ∧ Same V)
/-- Indicator of two triples related by the companion construction. -/
@[expose] def complementary (V : Side) := tag (DoubleTriple V ∧ Complementary V)

private theorem triple_glue (X Y : Finset I) :
    DoubleTriple (glue false X Y) ↔ X.card=3 ∧ Y.card=3 := by
  have y : width (glue false X Y) true=Y.card := (width_glue false X Y).2
  rw [DoubleTriple,(width_glue false X Y).1,y]

theorem coincident_count : (∑ V : Side, coincident V)=35 := by
  have c (X Y : Finset I) : coincident (glue false X Y)=tag (X.card=3 ∧ Y=X) := by
    apply same_tag
    have y : keys (glue false X Y) true=Y := glue_other false X Y
    rw [triple_glue,Same,glue_bit,y]
    constructor
    · rintro ⟨⟨x,_⟩,e⟩
      exact ⟨x,e.symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨⟨x,x⟩,rfl⟩
  rw [via_sides false]
  simp_rw [c,tag_index]
  rw [size_sum]
  norm_num [Nat.choose]

theorem complementary_count : (∑ V : Side, complementary V)=14 := by
  have c (X Y : Finset I) : complementary (glue false X Y)=tag (Free X ∧ Y=companion X) := by
    apply same_tag
    have y : keys (glue false X Y) true=Y := glue_other false X Y
    rw [triple_glue,Complementary,glue_bit,y]
    constructor
    · exact fun a => a.2
    · intro a
      obtain ⟨x,b,_⟩ := opposite_data (X:=X) (Y:=Y) a
      exact ⟨⟨x,b⟩,a⟩
  rw [via_sides false]
  simp_rw [c,tag_index]
  exact free_count

theorem six_card {V : Side} (b : DoubleTriple V) : V.card=6 := by
  have s := width_sum V false
  change width V false + width V true = V.card at s
  rw [b.1,b.2] at s
  exact s.symm

/-- Defect of a five-element wing against two triples. -/
@[expose] def secondBit (q : ℂ) (r : Bool) (U V : Side) : ℤ :=
  if Wing 5 r U ∧ DoubleTriple V then (defect (actual q) (U,V) : ℤ) else 0

theorem separate_bit (hq : IsPrimitiveRoot q 14) (r : Bool) (U V : Side) :
    secondBit q r U V = wide 5 r U * coincident V + remote 5 r U * complementary V := by
  by_cases a : Wing 5 r U
  · by_cases b : DoubleTriple V
    · have d : defect (actual q) (U,V) =
          if Same V ∨ Away r U ∧ Complementary V then 1 else 0 := by
        change min U.card V.card-actual q (U,V) = _
        rw [a.1,six_card b,min_eq_left (by decide : (5:ℕ)≤6),triple_rank hq a b]
        split_ifs <;> rfl
      by_cases h : Same V
      · have no : ¬ Complementary V := fun o => unequal (X:=keys V false) (Y:=keys V true) o h
        simp [secondBit,wide,coincident,remote,complementary,tag,a,b,h,no,d]
      · by_cases w : Away r U <;> by_cases l : Complementary V <;>
          simp [secondBit,wide,coincident,remote,complementary,tag,a,b,h,w,l,d]
    · simp [secondBit,wide,coincident,remote,complementary,tag,b]
  · simp [secondBit,wide,coincident,remote,complementary,tag,a]

theorem bit_sum (hq : IsPrimitiveRoot q 14) (r : Bool) :
    (∑ p : Masks, secondBit q r p.1 p.2)=8575+196 := by
  simp_rw [separate_bit hq]
  rw [Finset.sum_add_distrib,outer_sum (wide 5 r) coincident,
    outer_sum (remote 5 r) complementary,wide_count (by decide : (4:ℕ)≤5),
    remote_count,coincident_count,complementary_count]
  norm_num [Nat.choose]

/-- Sum of both wing orientations in the size-six case, zero otherwise. -/
@[expose] def secondCase (q : ℂ) (t : ℕ) (U V : Side) : ℤ :=
  if t=6 then secondBit q false U V + secondBit q true U V else 0

theorem second_at (q : ℂ) (t : ℕ) (U V : Side) :
    secondCase q t U V = if t=6 ∧ trailing 5 U ∧ DoubleTriple V then
      (defect (actual q) (U,V) : ℤ) else 0 := by
  have s := width_sum U false
  change width U false + width U true = U.card at s
  by_cases b : DoubleTriple V
  · unfold secondCase secondBit trailing Wing
    simp only [b,and_true,show (!true)=false from rfl,show (!false)=true from rfl]
    split_ifs <;> omega
  · simp [secondCase,secondBit,b]

theorem second_sum (hq : IsPrimitiveRoot q 14) (t : ℕ) :
    (∑ p : Masks, secondCase q t p.1 p.2)=if t=6 then 17542 else 0 := by
  by_cases e : t=6
  · simp only [secondCase,ite_eq_left e,Finset.sum_add_distrib,bit_sum hq]
    norm_num
  · simp [secondCase,e]

end RF.T41.Fourteen.Rows.Five
