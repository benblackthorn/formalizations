module

public import Cyc22EraseFourPairMask
public import Cyc22EraseFourPositionBound
public import Cyc22EraseSquareWall

public section

open Cyc22.Shared93 renaming Key → Z

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Paley
open scoped BigOperators Classical
open Cyc22.Rect.Grading.Over

variable {q : ℂ} {k : Bool} {A V : Finset G}

/-- Orient only by repeats, not by sorting the two widths. -/
theorem mask_left (hq : IsPrimitiveRoot q 22) (mem : (A,V) ∈ original q k)
    (u : doubled A = 0) (v : doubled V = 2) : ∃ r s c, A = plain r s c := by
  obtain ⟨loss,wall⟩ := Guard.underlying mem
  obtain ⟨a,b,_,t⟩ := (eleven_iff hq A V).mp loss
  change min (minoritySize A) (minoritySize V) = 4 at wall
  exact actual_mask hq a b u v (le_trans (by decide : 2 ≤ 4)
    (wall.symm.le.trans (min_le_left _ _))) t

theorem mask_right (hq : IsPrimitiveRoot q 22) (mem : (A,V) ∈ original q k)
    (u : doubled V = 0) (v : doubled A = 2) : ∃ r s c, V = plain r s c := by
  obtain ⟨loss,wall⟩ := Guard.underlying mem
  obtain ⟨a,b,_,t⟩ := (eleven_iff hq A V).mp loss
  change min (minoritySize A) (minoritySize V) = 4 at wall
  have rev : (subFourier q V A).rank = 10 := by rw [flip_rank q V A]; exact t
  exact actual_mask hq b a u v (le_trans (by decide : 2 ≤ 4)
    (wall.symm.le.trans (min_le_right _ _))) rev

theorem excluded02 (hq : IsPrimitiveRoot q 22) (p : Fiber q k 0 2) : False := by
  rcases p with ⟨⟨⟨A,V⟩,mem⟩,tag⟩
  change assignment (A,V) = (0,2) at tag
  unfold assignment at tag
  by_cases av : minoritySize A = 4 ∧ minoritySize V = 5
  · rw [ite_eq_left av] at tag
    obtain ⟨r,s,c,e⟩ := mask_left hq mem (congrArg Prod.fst tag) (congrArg Prod.snd tag)
    have h := av.1
    rw [e,(plain_size r s c).2.1] at h
    exact (by decide : (5 : ℕ) ≠ 4) h
  rw [ite_eq_right av] at tag
  by_cases va : minoritySize V = 4 ∧ minoritySize A = 5
  · rw [ite_eq_left va] at tag
    obtain ⟨r,s,c,e⟩ := mask_right hq mem (congrArg Prod.fst tag) (congrArg Prod.snd tag)
    have h := va.1
    rw [e,(plain_size r s c).2.1] at h
    exact (by decide : (5 : ℕ) ≠ 4) h
  rw [ite_eq_right va] at tag
  exact (by decide : (5 : ℕ) ≠ 0) (congrArg Prod.fst tag)

theorem read20 (hq : IsPrimitiveRoot q 22) (p : Fiber q k 2 0) :
    ∃ (V : Finset G) (r s : Bool) (c : Z),
      V.card = 11 ∧ minoritySize V = 4 ∧ doubled V = 2 ∧
      (p.val.val = (plain r s c,V) ∨ p.val.val = (V,plain r s c)) := by
  rcases p with ⟨⟨⟨A,V⟩,mem⟩,tag⟩
  obtain ⟨ca,cv,_,_⟩ := (eleven_iff hq A V).mp (Guard.underlying mem).1
  change assignment (A,V) = (2,0) at tag
  unfold assignment at tag
  by_cases av : minoritySize A = 4 ∧ minoritySize V = 5
  · rw [ite_eq_left av] at tag
    obtain ⟨r,s,c,e⟩ := mask_right hq mem (congrArg Prod.snd tag) (congrArg Prod.fst tag)
    exact ⟨A,r,s,c,ca,av.1,congrArg Prod.fst tag,Or.inr (congrArg (Prod.mk A) e)⟩
  rw [ite_eq_right av] at tag
  by_cases va : minoritySize V = 4 ∧ minoritySize A = 5
  · rw [ite_eq_left va] at tag
    obtain ⟨r,s,c,e⟩ := mask_left hq mem (congrArg Prod.snd tag) (congrArg Prod.fst tag)
    exact ⟨V,r,s,c,cv,va.1,congrArg Prod.fst tag,Or.inl (congrArg (fun x => (x,V)) e)⟩
  rw [ite_eq_right va] at tag
  exact False.elim ((by decide : (5 : ℕ) ≠ 2) (congrArg Prod.fst tag))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Paley
end
