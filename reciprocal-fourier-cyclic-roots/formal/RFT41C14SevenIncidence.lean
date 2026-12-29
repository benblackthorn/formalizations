module

public import RFT41C14SevenCover

public section

/- Clipping v−1 at zero is essential for v=0. For v=3 the deficiency is two, not a single
incidence. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

theorem complementary (size : X.card+Y.card=7) :
    Disjoint X Y ↔ Y=Xᶜ := by
  constructor
  · intro sep
    have full : (X ∪ Y).card=7 := (Finset.card_union_of_disjoint sep).trans size
    have empty : (X ∪ Y)ᶜ=(∅ : Finset I) := by
      rw [← Finset.card_eq_zero,Finset.card_compl,full,show Fintype.card I=7 by decide]
    ext i
    rw [Finset.mem_compl]
    constructor
    · exact fun hy hx => Finset.disjoint_left.mp sep hx hy
    · intro no
      by_contra out
      have h : i ∈ (X ∪ Y)ᶜ := Finset.mem_compl.mpr (by simp [no,out])
      rw [empty] at h
      exact Finset.notMem_empty _ h
  · rintro rfl
    exact Finset.disjoint_left.mpr (fun i hx hy => (Finset.mem_compl.mp hy) hx)

private theorem pointed_key (i : I) {j : ℕ} (pos : 0<j) :
    (∑ Y : Finset I, tag (Y.card=j ∧ i ∈ Y))=((6:ℕ).choose (j-1):ℤ) := by
  let P := Finset.powersetCard (j-1) ((Finset.univ:Finset I).erase i)
  have card : P.card=(6:ℕ).choose (j-1) := by
    unfold P
    rw [Finset.card_powersetCard,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,show Fintype.card I=7 by decide]
  rw [← card,← tag_mem]
  apply tag_bijection (fun Y : Finset I => Y.card=j ∧ i ∈ Y) (fun T => T ∈ P)
    (fun Y => Y.erase i) (insert i)
  · rintro Y ⟨h,mem⟩
    refine ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,Finset.insert_erase mem⟩
    · exact fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,Finset.mem_univ x⟩
    · rw [Finset.card_erase_of_mem mem,h]
  · intro T p
    obtain ⟨sub,h⟩ := Finset.mem_powersetCard.mp p
    have no : i ∉ T := fun hi => (Finset.mem_erase.mp (sub hi)).1 rfl
    refine ⟨⟨?_,by simp⟩,Finset.erase_insert no⟩
    rw [Finset.card_insert_of_notMem no,h]
    omega

theorem overlap_sum (X : Finset I) {j : ℕ} (pos : 0<j) :
    (∑ Y : Finset I, tag (Y.card=j)*((X ∩ Y).card:ℤ)) =
      (X.card:ℤ)*((6:ℕ).choose (j-1):ℤ) := by
  have cell (Y : Finset I) :
      tag (Y.card=j)*((X ∩ Y).card:ℤ) =
      ∑ i : I, tag (i ∈ X)*tag (Y.card=j ∧ i ∈ Y) := by
    rw [← tag_mem,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← tag_and,← tag_and]
    apply same_tag
    rw [Finset.mem_inter]
    tauto
  simp_rw [cell]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,pointed_key _ pos]
  rw [← Finset.sum_mul,tag_mem]

/-- Intersection size reduced by one with a lower bound of zero. -/
@[expose] def clipped (X Y : Finset I) : ℤ := (((X ∩ Y).card-1:ℕ):ℤ)

theorem clip_count (X : Finset I) {j : ℕ} (pos : 0<j) (size : X.card+j=7) :
    (∑ Y : Finset I, tag (Y.card=j)*clipped X Y) =
      (X.card:ℤ)*((6:ℕ).choose (j-1):ℤ) - ((7:ℕ).choose j:ℤ) + 1 := by
  have correction (Y : Finset I) :
      tag (Y.card=j)*clipped X Y =
      tag (Y.card=j)*((X ∩ Y).card:ℤ) - tag (Y.card=j) + tag (True ∧ Y=Xᶜ) := by
    by_cases h : Y.card=j
    · have e := (overlap_zero X Y).trans (complementary (X:=X) (Y:=Y) (by omega))
      by_cases z : (X ∩ Y).card=0
      · simp only [clipped,tag,ite_eq_left h,ite_eq_left (show True ∧ Y=Xᶜ from ⟨trivial,e.mp z⟩),z]
        norm_num
      · have no : Y≠Xᶜ := fun p => z (e.mpr p)
        simp only [tag,clipped,ite_eq_left h,
          ite_eq_right (show ¬(True ∧ Y=Xᶜ) from fun a => no a.2)]
        omega
    · have no : Y≠Xᶜ := by
        rintro rfl
        apply h
        rw [Finset.card_compl,show Fintype.card I=7 by decide]
        omega
      simp [tag,h,no]
  simp_rw [correction]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,overlap_sum _ pos,size_sum,tag_index]
  simp [tag]

theorem row_clip (s j : ℕ) (pos : 0<j) (size : s+j=7) :
    (∑ X : Finset I, ∑ Y : Finset I, tag (X.card=s ∧ Y.card=j)*clipped X Y) =
    ((7:ℕ).choose s : ℤ)*((s:ℤ)*((6:ℕ).choose (j-1):ℤ) - ((7:ℕ).choose j:ℤ) + 1) := by
  have row (X : Finset I) :
      (∑ Y : Finset I, tag (X.card=s ∧ Y.card=j)*clipped X Y) =
      tag (X.card=s)*((s:ℤ)*((6:ℕ).choose (j-1):ℤ) - ((7:ℕ).choose j:ℤ) + 1) := by
    simp_rw [tag_and,mul_assoc,← Finset.mul_sum]
    by_cases h : X.card=s
    · rw [clip_count X pos (by omega),h]
    · simp [tag,h]
  simp_rw [row]
  rw [← Finset.sum_mul,size_sum]

end RF.T41.Fourteen.Rows.Seven
