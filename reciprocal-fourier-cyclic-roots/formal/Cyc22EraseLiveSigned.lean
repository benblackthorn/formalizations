module

import Cyc22EraseLiveArm
public import Cyc22EraseLiveTone
public import Cyc22EraseLiveContact

public section

open Cyc22.Shared93 renaming cyclic → full_turn

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical
open Split (tag layer in_layer shortWave component)

variable {q : ℂ} {X Y : Finset G} {h w : G → ℂ}

/-- Short wave evaluated on the selected component of a pair. -/
@[expose] def pairWave (q : ℂ) (w : G → ℂ) (p : Bool × Key) :=
  shortWave q (component w p.1) p.2

theorem signal (hq : IsPrimitiveRoot q 22) (w : G → ℂ) (b : Bool) (x : Key) :
    wave q w (tag b x) =
      pairWave q w (false,x) + (if b then -1 else 1) * pairWave q w (true,x) := by
  rw [← LiveTwo.real_wave]
  exact Split.physical_split hq w b x

theorem lit (hq : IsPrimitiveRoot q 22) (cx : X.card = 11)
    (line : Lines q X Y h w) : ∃ p, pairWave q w p ≠ 0 := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (Xᶜ).card by rw [(size_eleven cx).1]; decide)
  obtain ⟨⟨b,x⟩,rfl⟩ := Split.address.surjective i
  have nz : wave q w (tag b x) ≠ 0 := (line.2.2.2 _).mpr hi
  rw [signal hq w b x] at nz
  by_cases e : pairWave q w (false,x) = 0
  · refine ⟨(true,x),?_⟩
    intro z
    exact nz (by rw [e,z,mul_zero,add_zero])
  exact ⟨(false,x),e⟩

theorem low_signal (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    {f : ℂ → Key} (sh : Shadow (q^12) (pairWave q w) f)
    (b : Bool) (n : ℕ) (size : (layer Y b).card = n) :
    Low n (fun x => f (pairWave q w (b,x))) := by
  have at_x (x : Key) :
      pairWave q w (b,x) = tone q (layer Y b) (component w b) x :=
    component_modes hq line b x
  have inside (x : Key) : tone q (layer Y b) (component w b) x ∈
      lattice (q^12) (pairWave q w) := by
    rw [← at_x]
    exact basic _ _ _
  simp only [at_x]
  exact low_modes hq sh n _ _ size inside

theorem signed_contact (hq : IsPrimitiveRoot q 22) (cx : X.card = 11) (cy : Y.card = 11)
    (line : Lines q X Y h w) (col : (layer Y true).card = 4) :
    ∃ W D, Contact (layer Xᶜ false) (layer Xᶜ true) W D := by
  have long : (layer Y false).card = 7 := by
    have total : Y.card = (layer Y false).card + (layer Y true).card :=
      Split.other_bit Y false
    rw [cy,col] at total
    exact Nat.add_right_cancel (show (layer Y false).card + 4 = 7 + 4 from total.symm)
  obtain ⟨f,s⟩ := shadow (full_turn hq) (lit hq cx line)
  have outside (b : Bool) (x : Key) (off : x ∉ layer Xᶜ b) :
      wave q w (tag b x) = 0 := by
    by_contra bad
    exact off ((in_layer Xᶜ b x).mpr ((line.2.2.2 _).mp bad))
  have mem (b : Bool) (x : Key) : pairWave q w (b,x) ∈ lattice (q^12) (pairWave q w) :=
    basic _ _ _
  refine ⟨_,_,contact_of_modes (low_signal hq line s false 7 long)
    (low_signal hq line s true 4 col) ?_ ?_ ?_⟩
  · intro x off
    have e := outside false x off
    rw [signal hq w false x] at e
    change pairWave q w (false,x) + 1 * pairWave q w (true,x) = 0 at e
    rw [one_mul] at e
    dsimp only
    rw [← s.mark.add (mem false x) (mem true x),e,s.mark.zero]
  · intro x off
    have e := outside true x off
    rw [signal hq w true x] at e
    change pairWave q w (false,x) + -1 * pairWave q w (true,x) = 0 at e
    rw [neg_one_mul,← sub_eq_add_neg] at e
    dsimp only
    rw [← s.mark.sub (mem false x) (mem true x),e,s.mark.zero]
  · obtain ⟨⟨b,x⟩,nz⟩ := s.detects
    refine ⟨x,?_⟩
    cases b
    · exact Or.inl nz
    · exact Or.inr nz

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
