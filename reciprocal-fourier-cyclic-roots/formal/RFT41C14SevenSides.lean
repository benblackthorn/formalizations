module

public import RFT41C14SevenLongCount

public section

/- Per physical bit, every incident pair is counted once by the two original key sets. No affine
quotient. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

/-- Predicate on a pair of residue subsets. -/
abbrev Test := Finset I → Finset I → Prop

/-- Indicator of a four-three split satisfying the selected residue predicate. -/
@[expose] def entry (r : Bool) (P : Test) (U : Side) :=
  tag (FourThree r U ∧ P (keys U r) (keys U (!r)))
/-- Indicator of a five-two split satisfying the selected residue predicate. -/
@[expose] def exitKey (k : Bool) (P : Test) (V : Side) :=
  tag (FiveTwo k V ∧ P (keys V k) (keys V (!k)))

/-- The second residue set is contained in the first. -/
@[expose] def nest (X Y : Finset I) := Y ⊆ X
/-- The two sets are disjoint and the second is a triple avoiding its mean. -/
@[expose] def apart (X Y : Finset I) := Disjoint X Y ∧ Free Y
/-- Unrestricted predicate on the two residue sets. -/
@[expose] def allKeys : Test := Function.const _ (Function.const _ True)

theorem entry_sum (r : Bool) (P : Test) :
    (∑ U : Side, entry r P U) =
      ∑ X : Finset I, ∑ Y : Finset I, tag (X.card=4 ∧ Y.card=3 ∧ P X Y) := by
  have eq (X Y : Finset I) : entry r P (glue r X Y)=tag (X.card=4 ∧ Y.card=3 ∧ P X Y) := by
    apply same_tag
    rw [FourThree,(width_glue r X Y).1,(width_glue r X Y).2,glue_bit,glue_other,and_assoc]
  rw [via_sides r]
  simp_rw [eq]

theorem exit_sum (k : Bool) (P : Test) :
    (∑ V : Side, exitKey k P V) =
      ∑ M : Finset I, ∑ N : Finset I, tag (M.card=5 ∧ N.card=2 ∧ P M N) := by
  have eq (M N : Finset I) : exitKey k P (glue k M N)=tag (M.card=5 ∧ N.card=2 ∧ P M N) := by
    apply same_tag
    rw [FiveTwo,(width_glue k M N).1,(width_glue k M N).2,glue_bit,glue_other,and_assoc]
  rw [via_sides k]
  simp_rw [eq]

theorem nest_sum (r : Bool) : (∑ U : Side, entry r nest U)=140 := by
  have row (X : Finset I) :
      (∑ Y : Finset I, tag (X.card=4 ∧ Y.card=3 ∧ nest X Y))=tag (X.card=4)*4 := by
    have cell (Y : Finset I) :
        tag (X.card=4 ∧ Y.card=3 ∧ nest X Y) =
          tag (X.card=4)*tag (Y ∈ Finset.powersetCard 3 X) := by
      rw [← tag_and]
      exact same_tag (by simp only [Finset.mem_powersetCard,nest]; tauto)
    simp_rw [cell]
    rw [← Finset.mul_sum,tag_mem,Finset.card_powersetCard]
    by_cases h : X.card=4
    · rw [h]; norm_num [Nat.choose]
    · simp [tag,h]
  rw [entry_sum]
  simp_rw [row]
  rw [← Finset.sum_mul,size_sum]
  norm_num [Nat.choose]

theorem apart_sum (r : Bool) : (∑ U : Side, entry r apart U)=14 := by
  have cell (X Y : Finset I) :
      tag (X.card=4 ∧ Y.card=3 ∧ apart X Y)=tag (Free Y ∧ X=Yᶜ) := by
    apply same_tag
    constructor
    · rintro ⟨x,y,d,f⟩
      have z : Y=Xᶜ := (complementary (X:=X) (Y:=Y) (by omega)).mp d
      exact ⟨f,by rw [z,compl_compl]⟩
    · rintro ⟨f,rfl⟩
      have x : (Yᶜ:Finset I).card=4 := by
        rw [Finset.card_compl,f.1,show Fintype.card I=7 by decide]
      have y := f.1
      exact ⟨x,y,(complementary (X:=Yᶜ) (Y:=Y) (by omega)).mpr (by simp),f⟩
  rw [entry_sum,Finset.sum_comm]
  simp_rw [cell,tag_index]
  exact free_count

theorem all_sum (k : Bool) : (∑ V : Side, exitKey k allKeys V)=441 := by
  rw [exit_sum]
  simp_rw [allKeys,Function.const_apply,and_true,tag_and,← Finset.mul_sum]
  rw [← Finset.sum_mul,size_sum,size_sum]
  norm_num [Nat.choose]

theorem matched_sum (k : Bool) : (∑ V : Side, exitKey k Matched V)=42 :=
  (exit_sum k Matched).trans matched_count

theorem one_row_sum (r : Bool) {t : I} (p : t=2 ∨ t= -1) :
    (∑ U : Side, entry r (ShortArm t) U)=42 :=
  (entry_sum r (ShortArm t)).trans (short_count p)

theorem one_col_sum (k l : Bool) :
    (∑ V : Side, exitKey k (LongArm l) V)=21 :=
  (exit_sum k (LongArm l)).trans (long_count l)

end RF.T41.Fourteen.Rows.Seven
