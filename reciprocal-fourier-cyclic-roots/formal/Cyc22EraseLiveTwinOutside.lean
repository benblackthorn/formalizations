module

public import Cyc22EraseLiveTwinProbe

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Split (tag in_layer)
open Split.Dyad (chi chi_add)
open Split.Trace (stripe)
open Deck (Suit Fields)

variable {q : ℂ} {X Y : Finset G} {I H : Suit} {a : Row} {h w : G → ℂ} {x : Key}

/-- Exclusion from the paired keys and the middle triple. -/
abbrev ShortGap (a : Row) (x : Key) := x ∉ a.p.keys ∪ a.m.keys

theorem absent (line : Lines q X Y h w) (sh : Shape X a)
    (miss : ShortGap a x) : wave q w (tag true x) ≠ 0 := by
  apply (line.2.2.2 _).mpr
  erw [← in_layer,bit_compl,Finset.mem_compl,(regions sh).1]
  exact miss

theorem at_false (hq : IsPrimitiveRoot q 22) (w : G → ℂ) (x : Key) :
    stripe q w true false x = wave q w (tag false x) := by
  rw [Split.Trace.stripe_expand hq,signal hq]
  change pairWave q w (true,x) + 1 * pairWave q w (false,x) =
    pairWave q w (false,x) + 1 * pairWave q w (true,x)
  ring

theorem signed_gap (hq : IsPrimitiveRoot q 22) (w : G → ℂ) (x : Key) :
    wave q w (tag true x) = stripe q w true false x - 2 * pairWave q w (true,x) := by
  rw [at_false hq,signal hq,signal hq]
  change pairWave q w (false,x) + (-1)*pairWave q w (true,x) =
    pairWave q w (false,x) + 1*pairWave q w (true,x) - 2*pairWave q w (true,x)
  ring

/-- Common missing position at which the entire reflection array vanishes. -/
abbrev NarrowGap (a : Row) (I H : Suit) (x : Key) : Prop :=
  ShortGap a x ∧ x ∉ a.r.keys ∪ a.m.keys ∧
  ∀ k, reflectR a I H x k = 0

theorem missing_short (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    (sh : Shape X a) (slots : Fields Y I H) (f : I.Proper)
    (good : Pivot a I H) (bad : NarrowGap a I H x) : False := by
  have zero : reflect (chi q) a I H x = 0 :=
    (reflect_image (chi_add hq) _ _ _ x).symm.trans (vanish_roll (q := q) bad.2.2)
  have e := signed_value hq line sh slots f good x
  rw [zero,zero_mul] at e
  have gone := (mul_eq_zero.mp e.symm).resolve_right (actual_pivot hq line sh slots f good)
  have cut : wave q w (tag false x) = 0 := by
    by_contra nz
    have mem := (line.2.2.2 _).mp nz
    erw [← in_layer,(regions sh).2] at mem
    exact bad.2.1 mem
  apply absent line sh bad.1
  rw [signed_gap hq,at_false hq,cut,gone,mul_zero,sub_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
