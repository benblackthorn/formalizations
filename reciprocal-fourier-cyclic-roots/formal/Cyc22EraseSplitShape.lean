module

import Cyc22LiveMove
public import Cyc22EraseSplitKernel
public import Cyc22EraseFlagsCut
public import Cyc22EraseSplitCounts

public section

/- Two independent necessary conditions on precisely the original
   supports. No reflection or swapping of counted labels is implicit. -/
open Cyc22.LengthInterface.Boundary renaming freq_count → reflected_card

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
open scoped Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

/-- Parity of the smaller layer with ties assigned to the even layer. -/
@[expose] def smallBit (V : Finset G) : Bool :=
  if (layer V false).card ≤ (layer V true).card then false else true

/-- Size of the smaller parity layer. -/
@[expose] def width (V : Finset G) := (layer V (smallBit V)).card

theorem bit_order (V : Finset G) : width V ≤ (layer V (!(smallBit V))).card := by
  by_cases h : (layer V false).card ≤ (layer V true).card
  · rw [width,smallBit,ite_eq_left h]
    exact h
  · rw [width,smallBit,ite_eq_right h]
    change (layer V true).card ≤ (layer V false).card
    exact (Nat.lt_of_not_ge h).le

theorem twice_width (V : Finset G) : 2 * width V ≤ V.card := by
  have h := bit_order V
  have n := other_bit V (smallBit V)
  change V.card = width V + (layer V (!(smallBit V))).card at n
  rw [two_mul,n]
  exact Nat.add_le_add_left h _

theorem difference (hq : IsPrimitiveRoot q 22) (A V : Finset G)
    (same : V.card = (Aᶜ).card) (size : V.card ≤ 11) :
    dim q A V ≤ max (width V - width Aᶜ) (width Aᶜ - width V) - (11 - V.card) :=
  Lowering.dimension hq A V (smallBit V) (smallBit Aᶜ)
    same size (bit_order V) (bit_order Aᶜ)

theorem positive (nx : x ≠ 0) (one : ExactSupport x V)
    (two : ExactSupport (wave q x) Aᶜ) : 0 < dim q A V := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    apply nx
    funext i
    by_contra ne
    exact h ⟨i,ne⟩
  have mem := (one i).mp hi
  have r := erase_column i mem (present (A := A) one two) hi
  have c := Finset.card_erase_add_one mem
  have p := read_rank q A V
  have t := read_rank q A (V.erase i)
  rw [r] at t
  have e : (subFourier q A V).rank + (dim q A (V.erase i) + 1) =
      (subFourier q A V).rank + dim q A V := by
    rw [← Nat.add_assoc,t,c,← p]
  rw [← Nat.add_left_cancel e]
  exact Nat.zero_lt_succ _

/-- Exceptional width pairs with zero or at most one paired key on the second side. -/
@[expose] def Hard (V W : Finset G) : Prop :=
  (width V = 2 ∧ (width W = 4 ∨ width W = 5) ∧ (paired W).card = 0) ∨
  (width V = 3 ∧ width W = 5 ∧ (paired W).card ≤ 1)

private theorem small_width {w n : ℕ} (h : 2*w≤n) (k : n≤11) : w≤5 := by
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_not_ge
  intro large
  have bad : 12≤11 := (Nat.mul_le_mul_left 2 large).trans (h.trans k)
  exact (by decide : ¬ (12:ℕ)≤11) bad

private theorem small_shapes :
    ∀ (a b : Fin 6) (u v : Fin 4),
      (2+v.val≤a.val ∧ 2+u.val≤b.val ∧
        2≤max (a.val-b.val) (b.val-a.val)) →
      ((a.val=2 ∧ (b.val=4 ∨ b.val=5) ∧ v.val=0) ∨
        (a.val=3 ∧ b.val=5 ∧ v.val≤1)) ∨
      ((b.val=2 ∧ (a.val=4 ∨ a.val=5) ∧ u.val=0) ∨
        (b.val=3 ∧ a.val=5 ∧ u.val≤1)) := by decide

private theorem sparse_codes :
    ∀ (n : Fin 11) (v a : Fin 6),
      (12≤n.val+v.val ∧ 12≤n.val+a.val ∧
        0<max (v.val-a.val) (a.val-v.val)-(11-n.val)) →
      n.val=10 ∧ 2≤max (v.val-a.val) (a.val-v.val) := by decide

theorem shapes (V W : Finset G)
    (s : width V ≤ 5) (t : width W ≤ 5)
    (x : 2 + (paired W).card ≤ width V) (y : 2 + (paired V).card ≤ width W)
    (sep : 2 ≤ max (width V - width W) (width W - width V)) :
    Hard V W ∨ Hard W V := by
  have vu : (paired W).card ≤ 3 := Nat.le_of_add_le_add_left (x.trans s)
  have uw : (paired V).card ≤ 3 := Nat.le_of_add_le_add_left (y.trans t)
  exact small_shapes ⟨width V,Nat.lt_succ_of_le s⟩
    ⟨width W,Nat.lt_succ_of_le t⟩ ⟨(paired V).card,Nat.lt_succ_of_le uw⟩
    ⟨(paired W).card,Nat.lt_succ_of_le vu⟩ ⟨x,y,sep⟩

theorem sparse_shape (hq : IsPrimitiveRoot q 22) (nx : x ≠ 0)
    (law : Law (primal q) x) (size : V.card < 11)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ) :
    V.card = 10 ∧ (Hard V Aᶜ ∨ Hard Aᶜ V) := by
  have same := sizes (A := A) law one two
  have lo := positive (A := A) nx one two
  have hi := difference hq A V same size.le
  have v := (layer_limits (A := A) hq nx law size one two (smallBit V)).1
  have u := (layer_limits (A := A) hq nx law size one two (smallBit Aᶜ)).2
  change 12 + (paired Aᶜ).card ≤ V.card + width V at v
  change 12 + (paired V).card ≤ V.card + width Aᶜ at u
  have sa := twice_width Aᶜ
  have sv := twice_width V
  have hv := small_width sv size.le
  have ha := small_width sa (same.symm.le.trans size.le)
  have vn : 12≤V.card+width V := (Nat.le_add_right 12 _).trans v
  have un : 12≤V.card+width Aᶜ := (Nat.le_add_right 12 _).trans u
  obtain ⟨ten,sep⟩ := sparse_codes ⟨V.card,size⟩
    ⟨width V,Nat.lt_succ_of_le hv⟩ ⟨width Aᶜ,Nat.lt_succ_of_le ha⟩
    ⟨vn,un,lo.trans_le hi⟩
  change V.card = 10 at ten
  rw [ten] at v u
  have x : 2+(paired Aᶜ).card≤width V := by
    apply Nat.le_of_add_le_add_left (a:=10)
    rw [← Nat.add_assoc]
    exact v
  have y : 2+(paired V).card≤width Aᶜ := by
    apply Nat.le_of_add_le_add_left (a:=10)
    rw [← Nat.add_assoc]
    exact u
  exact ⟨ten,shapes V Aᶜ hv ha x y sep⟩

theorem rank_shape (hq : IsPrimitiveRoot q 22) (ca : A.card = 11) (cv : V.card = 11)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ)
    (defect : 2 ≤ dim q A V) : Hard V Aᶜ ∨ Hard Aᶜ V := by
  have gc : Fintype.card G = 22 := ZMod.card 22
  have cw : (Aᶜ).card = 11 := by rw [Finset.card_compl,gc,ca]
  have hi := difference hq A V (cv.trans cw.symm) cv.le
  have lo := (bit_bound (A := A) hq ca cv one two (smallBit V)).2
  change dim q A V ≤ width V - (paired Aᶜ).card at lo
  obtain ⟨oy,back⟩ := across_support (A := A) hq one two
  have other := (bit_bound (A := freqZeros V) hq (reflected_card cv)
    cw oy back (smallBit Aᶜ)).2
  rw [← across hq A V,pair_card] at other
  change dim q A V ≤ width Aᶜ - (paired V).card at other
  have sa := twice_width Aᶜ
  have sv := twice_width V
  have hv := small_width sv cv.le
  have ha := small_width sa cw.le
  have widths {k p : ℕ} (h : 2≤k-p) : 2+p≤k := by
    exact (Nat.add_le_add_right h p).trans_eq
      (Nat.sub_add_cancel (Nat.lt_of_sub_pos ((by decide : 0<2).trans_le h)).le)
  have e : 11-V.card=0 := by rw [cv,Nat.sub_self]
  rw [e,Nat.sub_zero] at hi
  exact shapes V Aᶜ hv ha (widths (defect.trans lo)) (widths (defect.trans other))
    (defect.trans hi)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
