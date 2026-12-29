module

public import Cyc22EraseSquareWall
public import Cyc22EraseSplitShape
public import Cyc22EraseDihedralMaps

public section

open Cyc22.LengthInterface.Boundary renaming frequency_reverse → undo

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveBridge
open scoped Classical
open RadialBlock

attribute [local irreducible] roster rankTen

variable {q : ℂ} {A V : Finset G}

theorem width_min (S : Finset G) :
    Split.width S = min (Split.layer S false).card (Split.layer S true).card := by
  by_cases h : (Split.layer S false).card ≤ (Split.layer S true).card
  · rw [Split.width, Split.smallBit, ite_eq_left h, min_eq_left h]
  · rw [Split.width, Split.smallBit, ite_eq_right h, min_eq_right ((Nat.lt_of_not_ge h).le)]

theorem opposite_width (ca : A.card = 11) : Split.width Aᶜ = Split.width A := by
  have h := (size_eleven ca).2.2
  have l : (Split.layer Aᶜ false).card = (Split.layer A true).card := h true
  have r : (Split.layer Aᶜ true).card = (Split.layer A false).card := h false
  rw [width_min, width_min, l, r, min_comm]

theorem live_guard (hq : IsPrimitiveRoot q 22) (live : Live q A V) :
    (A,V) ∈ rankTen q ∧ Moves q A V ∧
    (Split.paired A).card < Split.width V ∧
    (Split.paired V).card < Split.width A ∧ Split.width V ≠ Split.width A := by
  obtain ⟨ca, cv, rk, lines⟩ := live
  have full := (support_read q A V).mpr lines
  have cross := strict_cross hq ca cv full
  obtain ⟨h, w, line⟩ := lines
  have ten : (A,V) ∈ rankTen q := by
    rw [ten_address hq,eleven_iff hq]
    exact ⟨ca,cv,full_fits hq ca cv full,rk⟩
  refine ⟨ten,
    moves_of_lines line, (cross (Split.smallBit V)).1, (cross (Split.smallBit A)).2, ?_⟩
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < V.card by rw [cv]; decide)
  have nw : w ≠ 0 := fun eq => (line.2.1 j).mpr hj (congrFun eq j)
  have pos := Split.positive (A := A) (q := q) nw line.2.1 line.2.2.2
  have d := Split.difference hq A V (cv.trans (size_eleven ca).1.symm) (le_of_eq cv)
  rw [opposite_width ca] at d
  intro eq
  rw [eq] at d
  simp only [Nat.sub_self,max_self,Nat.zero_sub] at d
  exact (Nat.not_lt_of_ge d) pos

/-- Moving rank-ten pair satisfying the ordered width and paired-count inequalities. -/
@[expose] def Narrow (q : ℂ) (A V : Finset G) : Prop :=
  (A,V) ∈ rankTen q ∧ Moves q A V ∧
    (Split.paired A).card < Split.width V ∧
    (Split.paired V).card < Split.width A ∧ Split.width V < Split.width A

/-- Marked lines with a reciprocal witness and nonzero difference of the ratio sums. -/
@[expose] def Test (q : ℂ) (A V : Finset G) : Prop :=
  ∃ h w z : G → ℂ, Lines q A V h w ∧ Dihedral.Heavy q A V h z ∧
    ((∑ j ∈ V, z j / w j) - ∑ i ∈ Aᶜ, wave q z i / wave q w i) ≠ 0

theorem tested (hq : IsPrimitiveRoot q 22) (live : Live q A V) :
    Test q A V ↔ Radial q A V := by
  rw [Dihedral.rows_iff hq live]
  simp only [Test, Pin.value, sub_eq_add_neg, add_comm]

theorem from_widths (hq : IsPrimitiveRoot q 22)
    (one : ∀ A V, Narrow q A V → Split.width V = 1 → False)
    (two : ∀ A V, Narrow q A V → Split.width V = 2 → Test q A V)
    (three : ∀ A V, Narrow q A V → Split.width V = 3 → Test q A V)
    (four : ∀ A V, Narrow q A V → Split.width V = 4 → Test q A V) :
    Transversality q := by
  have step : ∀ A V, Live q A V → Split.width V < Split.width A → Radial q A V := by
    intro A V live lt
    obtain ⟨rk, mv, ra, rv, _⟩ := live_guard hq live
    have n : Narrow q A V := ⟨rk, mv, ra, rv, lt⟩
    have ca := live.1
    have bound := Split.twice_width A
    have a5 : Split.width A ≤ 5 := by
      apply Nat.le_of_lt_succ
      apply Nat.lt_of_not_ge
      intro large
      have bad : 12 ≤ 11 :=
        (Nat.mul_le_mul_left 2 large).trans (bound.trans ca.le)
      exact (by decide : ¬ (12:ℕ)≤11) bad
    have widths : ∀ t : Fin 5, 1≤t.val →
        t.val=1 ∨ t.val=2 ∨ t.val=3 ∨ t.val=4 := by decide
    have sizes : Split.width V = 1 ∨ Split.width V = 2 ∨
        Split.width V = 3 ∨ Split.width V = 4 :=
      widths ⟨Split.width V,lt.trans_le a5⟩ (Nat.zero_lt_of_lt ra)
    apply (tested hq live).mp
    rcases sizes with h | h | h | h
    · exact (one A V n h).elim
    · exact two A V n h
    · exact three A V n h
    · exact four A V n h
  rintro ⟨A,V⟩ hp
  have live := (member q A V).mp hp
  rcases lt_or_gt_of_ne (live_guard hq live).2.2.2.2 with lt | lt
  · exact step A V live lt
  · obtain ⟨h,w,line⟩ := live.2.2.2
    have other := Dihedral.at_rows hq live.2.1 live.1 (Dihedral.paired line)
    exact (Dihedral.swap_valid hq other (step V A other lt)).2

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveBridge
