module

public import Cyc22EraseWallGateLabels
public import Cyc22EraseWallTags

public section

/- The two excluded one-pair directions are checked before
   sorting by width. There is no division by transpose. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped Classical
open Cyc22.Rect.Grading.Over

attribute [local irreducible] rankTen

variable {q : ℂ} {A V : Finset G}

theorem exclude_single (hq : IsPrimitiveRoot q 22) (ca : A.card = 11)
    (cv : V.card = 11) (wide : 2 ≤ minoritySize A)
    (rk : (subFourier q A V).rank = 10)
    (empty : (Split.paired A).card = 0) (one : (Split.paired V).card = 1) : False := by
  obtain ⟨P⟩ := Cyc22Tiny11.binary_place
  have kill := Split.Tiny.single_kill P hq ca cv wide empty one
  have zero : dim q A V = 0 := by rw [dim,kill]; simp
  have rr := read_rank q A V
  rw [rk,zero,cv] at rr
  exact (by decide : (10:ℕ) + 0 ≠ 11) rr

theorem repeats_large (hq : IsPrimitiveRoot q 22) (hit : (A,V) ∈ rankTen q) :
    2 ≤ max (Split.paired A).card (Split.paired V).card := by
  obtain ⟨wa,wv,_⟩ := limits hq hit
  have ne := unequal_repeats hq hit
  rw [ten_address hq,eleven_iff hq] at hit
  obtain ⟨ca,cv,_,rk⟩ := hit
  have one := exclude_single hq ca cv wa rk
  have two := exclude_single hq cv ca wv ((flip_rank q V A).trans rk)
  by_contra bad
  have small : max (Split.paired A).card (Split.paired V).card ≤ 1 :=
    Nat.le_of_lt_succ (lt_of_not_ge bad)
  have dich {n : ℕ} (h : n ≤ 1) : n = 0 ∨ n = 1 := by
    rcases lt_or_eq_of_le h with l | e
    · exact Or.inl (le_antisymm (Nat.le_of_lt_succ l) (Nat.zero_le _))
    · exact Or.inr e
  have aa := dich ((le_max_left _ _).trans small)
  have vv := dich ((le_max_right _ _).trans small)
  rcases aa with a|a <;> rcases vv with v|v
  · exact ne (a.trans v.symm)
  · exact one a v
  · exact two v a
  · exact ne (a.trans v.symm)

/-- Wall tags with at least one paired count at least two. -/
@[expose] def sharpTags : Finset WallTag :=
  wallTags.filter (fun z => 2 ≤ max z.2.2.1 z.2.2.2)

theorem sharp_iff (b d u v : ℕ) :
    (b,d,u,v) ∈ sharpTags ↔
      (2 ≤ b ∧ b < d ∧ d ≤ 5 ∧ u ≤ b ∧ v < b ∧ u ≠ v) ∧ 2 ≤ max u v := by
  rw [sharpTags,Finset.mem_filter,tag_iff]; rfl

theorem sharp_cover (hq : IsPrimitiveRoot q 22) (p : Finset G × Finset G)
    (hit : p ∈ rankTen q) : sectorKey p ∈ sharpTags := by
  rw [sharpTags,Finset.mem_filter]
  refine ⟨wall_tag hq p hit,?_⟩
  obtain ⟨A,V⟩ := p
  have big := repeats_large hq hit
  by_cases h : minoritySize A < minoritySize V
  · rw [sectorKey,ite_eq_left h]
    exact big
  · rw [sectorKey,ite_eq_right h]
    exact (show 2 ≤ max (Split.paired V).card (Split.paired A).card by
      rw [max_comm]; exact big)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
