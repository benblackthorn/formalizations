module

public import RFT41C14SixLayout

public section

/- Dyad containment and one clipped overlap, with the unused-key correction retained for the
disjoint row layers. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

/-- Constant contribution one for every pair of subsets. -/
@[expose] def flat : Fee := fun _ _ => 1
/-- Indicator function associated to a predicate on two subsets. -/
@[expose] def accepts (P : Finset I → Finset I → Prop) : Fee := fun X Y => tag (P X Y)
/-- Indicator of containment of the second layer in the first. -/
@[expose] def inside : Fee := accepts (fun X Y => Y ⊆ X)

theorem flat_bill {i j : ℕ} :
    bill i j flat =
      (if i=j then 1 else 2)*(((7:ℕ).choose i:ℤ)*((7:ℕ).choose j:ℤ)) := by
  unfold bill keyMass
  simp only [flat,mul_one,tag_and,← Finset.mul_sum,← Finset.sum_mul,size_sum]

theorem subset_count (i j : ℕ) (U : Finset I) (h : U.card=i) :
    (∑ Y : Finset I, tag (Y.card=j ∧ Y ⊆ U))=((i.choose j):ℤ) := by
  have eq (Y : Finset I) :
      tag (Y.card=j ∧ Y ⊆ U) = tag (Y ∈ Finset.powersetCard j U) := by
    apply same_tag
    rw [Finset.mem_powersetCard,and_comm]
  simp_rw [eq]
  rw [tag_mem,Finset.card_powersetCard,h]

theorem inside_bill {i j : ℕ} :
    bill i j inside =
      (if i=j then 1 else 2)*(((7:ℕ).choose i:ℤ)*(i.choose j:ℤ)) := by
  have row (X : Finset I) :
      (∑ Y : Finset I, tag (X.card=i ∧ Y.card=j)*inside X Y) =
        tag (X.card=i)*(i.choose j:ℤ) := by
    have cell (Y : Finset I) : tag (X.card=i ∧ Y.card=j)*inside X Y =
        tag (X.card=i)*tag (Y.card=j ∧ Y ⊆ X) := by
      rw [inside,accepts,tag_and,tag_and,mul_assoc]
    simp_rw [cell,← Finset.mul_sum]
    by_cases h : X.card=i
    · rw [subset_count i j X h]
    · simp [tag,h]
  unfold bill keyMass
  simp_rw [row]
  rw [← Finset.sum_mul,size_sum]

theorem disjoint_count (X : Finset I) (j : ℕ) :
    (∑ Y : Finset I, tag (Y.card=j ∧ Disjoint X Y))= ((7-X.card).choose j:ℤ) := by
  have e (Y : Finset I) : Disjoint X Y ↔ Y ⊆ Xᶜ := by
    constructor
    · intro d i hi
      exact Finset.mem_compl.mpr (fun h => Finset.disjoint_left.mp d h hi)
    · intro sub
      exact Finset.disjoint_left.mpr (fun i hx hy => Finset.mem_compl.mp (sub hy) hx)
  simp_rw [e]
  exact subset_count (7-X.card) j Xᶜ (by
    rw [Finset.card_compl,show Fintype.card I=7 by decide])

private theorem clip_at (X : Finset I) {j : ℕ} (pos : 0<j) :
    (∑ Y : Finset I, tag (Y.card=j)*Seven.clipped X Y)=
      (X.card:ℤ)*((6:ℕ).choose (j-1):ℤ)-((7:ℕ).choose j:ℤ)+((7-X.card).choose j:ℤ) := by
  have correction (Y : Finset I) :
      tag (Y.card=j)*Seven.clipped X Y =
        tag (Y.card=j)*((X ∩ Y).card:ℤ)-tag (Y.card=j)+tag (Y.card=j ∧ Disjoint X Y) := by
    by_cases w : Y.card=j
    · simp only [tag,ite_eq_left w,one_mul,Seven.clipped,← Seven.overlap_zero,
        and_iff_right w]
      split_ifs <;> omega
    · simp [w,tag]
  simp_rw [correction]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Seven.overlap_sum _ pos,
    size_sum,disjoint_count]

theorem clip_bill (i j : ℕ) (pos : 0<j) :
    bill i j Seven.clipped =
      (if i=j then 1 else 2)*(((7:ℕ).choose i:ℤ)*
        ((i:ℤ)*((6:ℕ).choose (j-1):ℤ)-((7:ℕ).choose j:ℤ)+((7-i).choose j:ℤ))) := by
  have row (X : Finset I) :
      (∑ Y : Finset I, tag (X.card=i ∧ Y.card=j)*Seven.clipped X Y) =
        tag (X.card=i)*((i:ℤ)*((6:ℕ).choose (j-1):ℤ)-
          ((7:ℕ).choose j:ℤ)+((7-i).choose j:ℤ)) := by
    simp_rw [tag_and,mul_assoc,← Finset.mul_sum,clip_at X pos]
    by_cases h : X.card=i
    · rw [h]
    · simp [tag,h]
  unfold bill keyMass
  simp_rw [row]
  rw [← Finset.sum_mul,size_sum]

end RF.T41.Fourteen.Rows.SixTally
