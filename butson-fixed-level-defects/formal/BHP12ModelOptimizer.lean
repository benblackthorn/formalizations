module

public import BHP12ModelChange
public import BHP12ModelLength
public import BHT11BaseAdapter
public import BHP12CoupledFive
public import BHP12ClockLifts

import BHP12ClockCyclic
import BHP12ClockOriginal

public section

/- Signed order comparison on the explicit Family 5 model. The decoder is
   the only per-tuple input. No proof of universal coverage is hidden here. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer
open Butson.ShiftChart.BaseComparison (exceptional)
open Butson.DirectionLaw.Exceptional.Words (Letter oldRun)
open Modes Modes.Quintic
local notation "Z" => (ZMod 5)
private theorem exceptional_act (w : Letter) (z : Exceptional.Slot) :
    act exceptional (physicalUnit w) z =
      Exceptional.Clock.act Exceptional.colour w.val z := by
  have f (k t : Exceptional.F) :
      exceptional (residue k) (residue t) = residue (Exceptional.colour k t) :=
    Butson.ShiftChart.BaseComparison.exceptional_at (residue k) (residue t)
  have g (k t : Exceptional.F) :
      (exceptional (residue k)).symm (residue t) = residue (Exceptional.colour k t) := by
    apply (exceptional (residue k)).injective
    rw [Equiv.apply_symm_apply, f, Exceptional.invol]
  obtain ⟨t,l,h,d⟩ := z
  change act exceptional (physicalUnit w) (residue t,residue l,residue h,residue d) = _
  simp only [act,sendD,sendT,sendL,unit_inverse,unit_value,f,g,residue_mul,residue_sub]; rfl

theorem exceptional_turn : turn exceptional = Exceptional.T := by
  funext z
  let w : Letter := ⟨1,by decide⟩
  have e := exceptional_act w z
  rw [show physicalUnit w = 1 from physicalUnit_one] at e
  exact e.trans (Exceptional.Clock.original z)

theorem exceptional_word : word exceptional = oldRun := by
  funext xs z
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    change act exceptional (physicalUnit w) (word exceptional xs z) =
      Exceptional.Clock.act Exceptional.colour w.val (oldRun xs z)
    rw [ih]; exact exceptional_act w (oldRun xs z)

theorem exceptional_orders : cyclic exceptional = 10 ∧ joint exceptional = 6635520 := by
  constructor
  · unfold cyclic powers
    rw [exceptional_turn]
    exact Exceptional.Cyclic.cyclic_size
  · unfold joint image
    rw [exceptional_word]
    exact Exceptional.Words.Sync.original_size

/- For 0<c≤g, the gap is (g-c)/(c*g); compare to (6635520-10)/(10*6635520).
   Natural subtraction is used only alongside that size inequality. -/
/-- Gap numerator `g-c` multiplied by the exceptional cyclic and joint orders. -/
@[expose] def scaled (c g : ℕ) := 10*6635520*(g-c)
/-- Numerator of the exceptional reciprocal-order difference multiplied by `cg`. -/
@[expose] def bound (c g : ℕ) := (6635520-10)*c*g

theorem strict_numeric {c g : ℕ} (hc : 0<c) (hcg : c≤g) (h : c=g ∨ 15≤c) :
    scaled c g < bound c g := by
  rcases h with e | large
  · subst g
    have h0 : (0 : ℕ) < 6635520-10 := by decide
    simpa only [scaled,bound,Nat.sub_self,Nat.mul_zero] using Nat.mul_pos (Nat.mul_pos h0 hc) hc
  · have h1 : 10*6635520 < (6635520-10)*c :=
      Nat.lt_of_lt_of_le (by decide : 10*6635520 < (6635520-10)*15)
        (Nat.mul_le_mul_left _ large)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le g c))
      (Nat.mul_lt_mul_of_pos_right h1 (Nat.lt_of_lt_of_le hc hcg))

/-- Equivalence to the constant family, the exceptional family or one of the eight test models. -/
@[expose] def Decoded (π : Family 5) : Prop :=
  Related plain π ∨ Related exceptional π ∨ ∃ r : Test, Related (model r) π

theorem attained : Related exceptional exceptional := by
  refine ⟨Equiv.refl Z,1,0,fun _ => 1,fun _ => 0,?_⟩
  intro k s
  change exceptional k s = (1 : Z) * exceptional (1*k+0) s + 0
  simp only [one_mul,add_zero]

theorem optimal (π : Family 5) (dec : Decoded π) :
    0 < cyclic π ∧ cyclic π ≤ joint π ∧
    scaled (cyclic π) (joint π) ≤ bound (cyclic π) (joint π) ∧
    (scaled (cyclic π) (joint π) = bound (cyclic π) (joint π) ↔ Related exceptional π) := by
  classical
  obtain ⟨hp,hle⟩ := sizes π
  refine ⟨hp,hle,?_⟩
  by_cases h : Related exceptional π
  · obtain ⟨hc,hg⟩ := same_sizes h
    have e : scaled (cyclic π) (joint π) = bound (cyclic π) (joint π) := by
      rw [hc,hg,exceptional_orders.1,exceptional_orders.2]
      unfold scaled bound
      rw [Nat.mul_comm (10*6635520),← Nat.mul_assoc]
    exact ⟨le_of_eq e,⟨fun _ => h,fun _ => e⟩⟩
  · have small : cyclic π = joint π ∨ 15 ≤ cyclic π := by
      rcases dec with hf | he | ⟨r,hr⟩
      · obtain ⟨hc,hg⟩ := same_sizes hf
        exact Or.inl (hc.trans (fourier_zero.trans hg.symm))
      · exact False.elim (h he)
      · right
        rw [(same_sizes hr).1]
        exact fifteen r
    have strict := strict_numeric hp hle small
    exact ⟨Nat.le_of_lt strict,⟨fun e => False.elim (ne_of_lt strict e),
      fun he => False.elim (h he)⟩⟩

theorem literal_attains :
    scaled (cyclic exceptional) (joint exceptional) =
      bound (cyclic exceptional) (joint exceptional) :=
  (optimal exceptional (Or.inr (Or.inl attained))).2.2.2.mpr attained

end Butson.DirectionLaw.Optimizer
