module

public import ConductorDescent.NineMotion.Middle.Boxes

/-!
# Ordering the keys and detecting their last intervals

A change of key is allowed precisely after a record ending
at 2^42−1. The key increases strictly at such a change.
Hence the last records count distinct keys.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Panel

open Lanes Search Finset

/-- Flag intervals ending at the greatest possible 42-bit endpoint. -/
@[expose] def lastBits (z : Packet) : ℕ :=
  signs (rows z) width ((upper z : ℤ) - (2^42-1 : ℤ)*stripe (rows z) width)

/-- Keys increase weakly, and strictly just after a final interval. -/
@[expose] def link (z : Packet) : Prop :=
  ascending (rows z) width (keys z) 28 false = stripe (rows z-1) width ∧
  ascending (rows z) width (keys z) 28 true = (lastBits z &&& stripe (rows z-1) width)

instance (z : Packet) : Decidable (link z) := by unfold link; infer_instance

variable {z : Packet} {a r i j : ℕ}

theorem last_bit (hr : r < rows z) :
    (lastBits z).testBit (r*width) = true ↔ right z r + 1 = limit := by
  rw [lastBits,upper_word,stripe_word _ (by decide),times,minus,check_bit (by decide) _ hr]
  · have := right_lt z r
    unfold limit at *
    omega
  intro k _
  have := right_lt z k
  unfold limit at this
  dsimp only [width]
  omega

theorem count_keys (hn : rows z < 2^width-1) :
    Lanes.count (rows z) width (lastBits z) =
      ((range (rows z)).filter fun i => right z i+1=limit).card :=
  number (by decide) hn _ fun _ hi => last_bit hi

theorem adjacent (h : link z) (hr : r+1 < rows z) :
    keyAt z r ≤ keyAt z (r+1) ∧
      (keyAt z r < keyAt z (r+1) ↔ right z r + 1 = limit) := by
  have ha := ascending_bit (by decide : 28 < width) (keys z) false hr
  have hb := ascending_bit (by decide : 28 < width) (keys z) true hr
  have ht : r < rows z-1 := by omega
  rw [h.1,one (by decide) ht] at ha
  rw [h.2,Nat.testBit_and,one (by decide) ht,Bool.and_true,last_bit (by omega)] at hb
  exact ⟨ha.mp rfl,hb.symm⟩

theorem monotone (h : link z) (hi : i ≤ j) (hj : j < rows z) :
    keyAt z i ≤ keyAt z j := by
  induction j with
  | zero => rw [show i=0 by omega]
  | succ j ih =>
    rcases hi.eq_or_lt with rfl|hl
    · exact le_rfl
    exact (ih (by omega) (by omega)).trans (adjacent h hj).1

theorem earlier (h : link z) (he : right z i+1=limit) (hi : i < j) (hj : j < rows z) :
    keyAt z i < keyAt z j := by
  exact ((adjacent h (show i+1 < rows z by omega)).2.mpr he).trans_le (monotone h hi hj)

theorem reach (h : link z) (hr : r < rows z) {u : ℕ} (ha : a ≤ u)
    (hu : u ≤ right z r) :
    ∃ j < rows z, keyAt z j = keyAt z r ∧ left z a j ≤ u ∧ u ≤ right z j := by
  induction r with
  | zero => exact ⟨0,hr,rfl,ha,hu⟩
  | succ r ih =>
    by_cases hl : left z a (r+1) ≤ u
    · exact ⟨r+1,hr,rfl,hl,hu⟩
    rw [left,ite_eq_right (Nat.succ_ne_zero r),Nat.add_sub_cancel] at hl
    have hi := right_lt z r
    have hh : right z r + 1 ≠ limit := fun he => by rw [he,Nat.mod_self] at hl; omega
    rw [Nat.mod_eq_of_lt (by omega)] at hl
    have he := adjacent h hr
    obtain ⟨j,hj,eq,lj,uj⟩ := ih (by omega) (by omega)
    exact ⟨j,hj,eq.trans (he.1.eq_of_not_lt (mt he.2.mp hh)),lj,uj⟩

end ConductorDescent.NineMotion.Middle.Panel
