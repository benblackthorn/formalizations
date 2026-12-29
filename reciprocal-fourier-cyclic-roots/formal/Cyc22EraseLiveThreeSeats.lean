module

import Cyc22EraseLiveLabels
public import Cyc22EraseLiveThreeStroke
public import Cyc22EraseFixedVisit

public section

/- Convert the actual narrower-column sectors, retaining the original repeat order. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree
open scoped BigOperators
open Cyc22.LengthInterface.Boundary

attribute [local irreducible] rankTen

theorem ev_tag : ∀ x : Axis, Split.tag false x = ev x := by
  change ∀ x : Axis, Split.tag false (show Split.Key from x) = ev x
  decide
theorem od_tag : ∀ x : Axis, Split.tag true x = od x := by
  change ∀ x : Axis, Split.tag true (show Split.Key from x) = od x
  decide

theorem short_tag (S : Finset G) : short S = Split.layer S true := by
  ext x
  refine Iff.trans ?_ (LiveTwo.key_mem_layer S true x).symm
  rw [od_tag]
  simp [short]

theorem holes_tag (S : Finset G) : holes S = (Split.layer S false)ᶜ := by
  ext x
  erw [Finset.mem_compl,Split.in_layer,ev_tag]
  simp [holes]

theorem both_tag (S : Finset G) : doubled S = Split.paired S := by
  ext x
  erw [Split.paired,Split.vacant,Finset.mem_inter,Split.in_layer,Split.in_layer,ev_tag,od_tag]
  simp [doubled]

theorem gap_tag (S : Finset G) : missed S = Split.paired Sᶜ := by
  ext x
  erw [Split.paired,Split.vacant,Finset.mem_inter,Split.in_layer,Split.in_layer,ev_tag,od_tag]
  simp [missed]

theorem complementary (S : Finset G) (c : S.card = 11) :
    (holes S).card = (short S).card ∧ (missed S).card = (doubled S).card := by
  have count : (Split.layer S false).card + (Split.layer S true).card = 11 :=
    (Split.split_card S).symm.trans c
  have card : Fintype.card (Fin 11) = 11 := by decide
  constructor
  · erw [short_tag,holes_tag,Finset.card_compl,card]
    exact (congrArg (fun n : ℕ => n - (Split.layer S false).card) count.symm).trans
      (Nat.add_sub_cancel_left _ _)
  · have o : missed S = (Split.layer S false ∪ Split.layer S true)ᶜ := by
      ext x
      erw [Finset.mem_compl,Finset.mem_union,Split.in_layer,Split.in_layer,ev_tag,od_tag]
      by_cases h : ev x ∈ S <;> simp [missed,h]
    have e := Finset.card_union_add_card_inter (Split.layer S false) (Split.layer S true)
    erw [o,both_tag,Split.paired,Finset.card_compl,card]
    exact (congrArg (fun n : ℕ =>
        n - (Split.layer S false ∪ Split.layer S true).card) (e.trans count).symm).trans
      (Nat.add_sub_cancel_left _ _)

theorem alone_size (S : Finset G) : (doubled S).card + (alone S).card = (short S).card := by
  have d : Disjoint (doubled S) (alone S) := by
    rw [Finset.disjoint_left]
    exact fun _ a b => (Finset.mem_filter.mp b).2.1 (Finset.mem_filter.mp a).2.1
  have u : doubled S ∪ alone S = short S := by
    ext x
    by_cases h : ev x ∈ S <;> simp [doubled,alone,short,h]
  rw [← Finset.card_union_of_disjoint d,u]

/-- Admissible pairs of doubled counts for the moving third wall. -/
@[expose] def Branch (u v : ℕ) : Prop :=
  (v = 0 ∧ (u = 2 ∨ u = 3)) ∨
  (v = 1 ∧ (u = 2 ∨ u = 3)) ∨
  (v = 2 ∧ (u = 0 ∨ u = 1 ∨ u = 3))

theorem Branch.small_overlap {u v k : ℕ} (f : Branch u v)
    (small : v ≤ 1) (count : u + k = 3) : k ≤ 1 := by
  have low : 2 ≤ u := by
    rcases f with ⟨_,j⟩|⟨_,j⟩|⟨v2,_⟩
    · rcases j with j|j <;> rw [j]; decide
    · rcases j with j|j <;> rw [j]; decide
    · exact ((by decide : ¬ (2:ℕ) ≤ 1) (v2.ge.trans small)).elim
  have bound : 2 + k ≤ 2 + 1 := (Nat.add_le_add_right low _).trans count.le
  exact Nat.le_of_add_le_add_left bound

theorem Branch.two_overlap {u v k : ℕ} (f : Branch u v)
    (two : v = 2) (count : u + k = 3) : k = 0 ∨ k = 2 ∨ k = 3 := by
  rcases f with ⟨z,_⟩|⟨o,_⟩|⟨_,e|e|e⟩
  · exact ((by decide : (2:ℕ) ≠ 0) (two.symm.trans z)).elim
  · exact ((by decide : (2:ℕ) ≠ 1) (two.symm.trans o)).elim
  · rw [e, Nat.zero_add] at count
    exact Or.inr (Or.inr count)
  · rw [e, Nat.add_comm] at count
    exact Or.inr (Or.inl (Nat.succ.inj count))
  · rw [e, Nat.add_comm] at count
    exact Or.inl (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj count)))

theorem two_removed {v k d : ℕ} (count : v + k = d) (two : v = 2)
    (wide : d = 4 ∨ d = 5) : k = 2 ∨ k = 3 := by
  rw [two, Nat.add_comm] at count
  rcases wide with h|h
  · exact Or.inl (Nat.succ.inj (Nat.succ.inj (count.trans h)))
  · exact Or.inr (Nat.succ.inj (Nat.succ.inj (count.trans h)))

theorem labels {q : ℂ} {A V : Finset G} (hq : IsPrimitiveRoot q 22)
    (n : LiveBridge.Narrow q A V) (small : Split.width V = 3) :
    (Split.width A = 4 ∨ Split.width A = 5) ∧
      Branch (Split.paired V).card (Split.paired A).card := by
  have member := sharp_cover hq (A,V) n.1
  rw [LiveTwo.sector n,small] at member
  obtain ⟨⟨_,lt,hi,cu,cv,ne⟩,m⟩ := (sharp_iff _ _ _ _).mp member
  have widths : Split.width A = 4 ∨ Split.width A = 5 := by
    rcases lt_or_eq_of_le hi with h|h
    · exact Or.inl (le_antisymm (Nat.le_of_lt_succ h) lt)
    · exact Or.inr h
  have classify : ∀ u : Fin 4, ∀ v : Fin 3, u.val ≠ v.val →
      2 ≤ max u.val v.val → Branch u.val v.val := by
    intro u v
    have bound : u.val < 4 := u.isLt
    have boundV : v.val < 3 := v.isLt
    unfold Branch
    omega
  exact ⟨widths, classify ⟨_, Nat.lt_succ_of_le cu⟩ ⟨_, cv⟩ ne m⟩

theorem pick (S : Finset Axis) (c : 2 ≤ S.card) :
    ∃ x y : Axis, x ∈ S ∧ y ∈ S ∧ x ≠ y := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp
    (show 0 < S.card by exact (by decide : 0 < (2 : ℕ)).trans_le c)
  have e := Finset.card_erase_add_one hx
  obtain ⟨y,hy⟩ := Finset.card_pos.mp
    (show 0 < (S.erase x).card by exact Nat.le_of_succ_le_succ (c.trans e.ge))
  obtain ⟨n,h⟩ := Finset.mem_erase.mp hy
  exact ⟨x,y,hx,h,Ne.symm n⟩

theorem picked_pair (S : Finset Axis) (c : S.card = 2) :
    ∃ p : Dyad, p.1 ≠ p.2 ∧ S = Triple.pair p := by
  obtain ⟨x,y,hx,hy,n⟩ := pick S c.ge
  refine ⟨(x,y),n,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro z hz
    change z ∈ ({x,y} : Finset Axis) at hz
    rcases Finset.mem_insert.mp hz with e|e
    · exact e.symm ▸ hx
    · exact (Finset.mem_singleton.mp e).symm ▸ hy
  · change S.card ≤ ({x,y} : Finset Axis).card
    rw [c,Finset.card_insert_of_notMem (by simp [n]),Finset.card_singleton]

theorem picked_three (S : Finset Axis) (c : S.card = 3) :
    ∃ t : Triad, Separate t ∧ S = Triple.triple t := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by rw [c]; decide)
  have e := Finset.card_erase_add_one hx
  obtain ⟨p,n,hp⟩ := picked_pair (S.erase x) (Nat.succ.inj (e.trans c))
  have a : p.1 ∈ S.erase x := by rw [hp]; simp [Triple.pair]
  have b : p.2 ∈ S.erase x := by rw [hp]; simp [Triple.pair]
  refine ⟨(x,p.1,p.2),⟨Ne.symm (Finset.mem_erase.mp a).1,
    Ne.symm (Finset.mem_erase.mp b).1,n⟩,?_⟩
  change S = insert x (Triple.pair p)
  rw [← hp,Finset.insert_erase hx]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree
end
