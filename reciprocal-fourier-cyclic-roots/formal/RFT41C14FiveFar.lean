module

public import RFT41C14FiveFibre

public section

/- The mean n of the omitted triple supplies the original singleton. There is no choice of its
location after the triple is specified, and its actual parity is retained. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Five
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four
open scoped Classical

/-- Mean of three residues using the inverse of three modulo seven. -/
@[expose] def mean (T : Finset I) := 5*total T
/-- A triple that does not contain its mean. -/
@[expose] def Free (T : Finset I) : Prop := T.card=3 ∧ mean T ∉ T

theorem mean_iff (T : Finset I) (n : I) : total T=3*n ↔ n=mean T := by
  unfold mean
  constructor
  · intro e
    rw [e,← mul_assoc,show (5:I)*3=1 by decide,one_mul]
  · intro e
    rw [e,← mul_assoc,show (3:I)*5=1 by decide,one_mul]

theorem free_count : (∑ T : Finset I, tag (Free T))=14 := by
  have cell (T N : Finset I) :
      tag (Marked T N)=tag ((T.card=3 ∧ mean T ∈ T) ∧ N={mean T}) := by
    apply same_tag
    constructor
    · intro a
      obtain ⟨n,rfl⟩ := singleton a.2.1
      obtain ⟨sz,inc,tot⟩ := (at_singleton _ _).mp a
      rw [(mean_iff T n).mp tot] at inc ⊢
      exact ⟨⟨sz,inc⟩,rfl⟩
    · rintro ⟨⟨sz,inc⟩,rfl⟩
      exact (at_singleton _ _).mpr ⟨sz,inc,(mean_iff _ _).mpr rfl⟩
  have marked := pointed_count
  simp_rw [cell,tag_index] at marked
  have cnt (T : Finset I) : tag (Free T)=tag (T.card=3)-tag (T.card=3 ∧ mean T ∈ T) := by
    by_cases h : mean T ∈ T <;> by_cases q : T.card = 3 <;> simp [tag,Free,h,q]
  simp_rw [cnt]
  rw [Finset.sum_sub_distrib,size_sum,marked]
  norm_num [Nat.choose]

theorem far_index (M N : Finset I) :
    Far M N ↔ Free Mᶜ ∧ N={mean Mᶜ} := by
  have card : (Mᶜ : Finset I).card=3 ↔ M.card=4 := by
    rw [Finset.card_compl,show Fintype.card I=7 by decide]
    omega
  constructor
  · intro a
    obtain ⟨n,rfl⟩ := singleton a.2.1
    obtain ⟨sz,inc,tot⟩ := (far_at _ _).mp a
    rw [(mean_iff _ _).mp tot] at inc ⊢
    exact ⟨⟨card.mpr sz,by simpa using inc⟩,rfl⟩
  · rintro ⟨⟨sz,inc⟩,rfl⟩
    exact (far_at _ _).mpr ⟨card.mp sz,by simpa using inc,(mean_iff _ _).mpr rfl⟩

theorem far_count : (∑ M : Finset I, ∑ N : Finset I, tag (Far M N))=14 := by
  have cell (M N : Finset I) : tag (Far M N)=tag (Free Mᶜ ∧ N={mean Mᶜ}) :=
    same_tag (far_index M N)
  simp_rw [cell,tag_index]
  rw [← free_count]
  apply tag_bijection (fun M => Free Mᶜ) Free (fun M => Mᶜ) (fun T => Tᶜ)
  · intro M h
    exact ⟨h,by simp⟩
  · intro T h
    exact ⟨by simpa using h,by simp⟩

/-- Indicator of the inside configuration of a triple. -/
@[expose] def insideTag (r : Bool) (U : Side) := tag (Triple r U ∧ Inside r U)
/-- Indicator of the outer configuration of a triple. -/
@[expose] def special (r : Bool) (U : Side) := tag (Triple r U ∧ Outer r U)
/-- Indicator of a wing satisfying the separation condition. -/
@[expose] def remote (t : ℕ) (e : Bool) (V : Side) := tag (Wing t e V ∧ Away e V)

theorem inner_count (r : Bool) : (∑ U : Side, insideTag r U)=105 := by
  have cell (X Y : Finset I) : insideTag r (glue r X Y)=tag (X.card=3 ∧ Y.card=2 ∧ Y ⊆ X) := by
    apply same_tag
    rw [Triple,Inside,(width_glue r X Y).1,(width_glue r X Y).2,glue_bit,glue_other]
    tauto
  rw [via_sides r]
  simp_rw [cell]
  exact nested_count

theorem special_at (r : Bool) : (∑ U : Side, special r U)=42 := by
  have cell (X Y : Finset I) :
      special r (glue r X Y)=tag (X.card=3 ∧ Y.card=2 ∧ Special X Y) := by
    apply same_tag
    rw [Triple,Outer,(width_glue r X Y).1,(width_glue r X Y).2,glue_bit,glue_other]
    tauto
  rw [via_sides r]
  simp_rw [cell]
  exact special_count

theorem remote_count (t : ℕ) (e : Bool) :
    (∑ V : Side, remote t e V) = if t=5 then 14 else 0 := by
  have cell (M N : Finset I) : remote t e (glue e M N)=tag (t=5 ∧ Far M N) := by
    apply same_tag
    rw [Wing,glue_sum,(width_glue e M N).2,Away,glue_bit,glue_other]
    constructor
    · rintro ⟨⟨sum,_⟩,h⟩
      exact ⟨by rw [← sum,h.1,h.2.1],h⟩
    · rintro ⟨sz,h⟩
      exact ⟨⟨by rw [h.1,h.2.1,sz],h.2.1⟩,h⟩
  rw [via_sides e]
  simp_rw [cell,tag_and (t=5),← Finset.mul_sum]
  rw [far_count]
  by_cases h : t=5 <;> simp [tag,h]

end RF.T41.Fourteen.Rows.Five
