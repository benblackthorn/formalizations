module

public import Cyc22EraseSplitShiftSlots

public section

/- In each original inverse row, the same h multiplies a short
   amplitude by chi(h*s), and the complete row by chi(y*h).
   Each surviving frequency entry contributes a factor of two. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
open scoped BigOperators Classical
open Dyad
open Trace
open Quartic

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

/-- Selected layer coordinate multiplied by a character phase. -/
@[expose] def entry (q : ℂ) (x : G → ℂ) (b : Bool) (h s : F) :=
  chi q (h*s)*component x b s

theorem phase_entry (hq : IsPrimitiveRoot q 22) (x : G → ℂ)
    (b : Bool) (h s j y : F) :
    entry q x b h s * chi q ((s-y)*(j-h)) =
      chi q (y*h)*chi q (-(y*j))*(chi q (j*s)*component x b s) := by
  have e : chi q (h*s)*chi q ((s-y)*(j-h)) =
      chi q (y*h)*chi q (-(y*j))*chi q (j*s) := by
    rw [← chi_add hq,← chi_add hq,← chi_add hq]
    congr 1
    ring
  calc
    _ = chi q (h*s)*chi q ((s-y)*(j-h))*component x b s := by unfold entry; ring
    _ = _ := by rw [e]; ring

theorem shifted_row (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (empty : (paired Aᶜ).card = 0) (b d : Bool) (a t c h : F)
    (at' : a ≠ t) (ac : a ≠ c) (tc : t ≠ c)
    (sites : layer V b = {a,t,c}) (y : F)
    (long : y ∉ layer V (!b)) (short : y ∉ layer V b) :
    entry q x b h a * tones q (moved (layer Aᶜ d) h) (a-y) +
    entry q x b h t * tones q (moved (layer Aᶜ d) h) (t-y) +
    entry q x b h c * tones q (moved (layer Aᶜ d) h) (c-y) = 0 := by
  let P : Finset F := layer Aᶜ d
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  calc
    _ = chi q (y*h) * (∑ j ∈ P,
          chi q (-(y*j)) * stripe q x b d j) := by
      unfold tones
      erw [moved_sum P,moved_sum P,moved_sum P]
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [stripe_pair hq hx b d j (Disjoint.other_zero (A := A) empty d j hj),
        three_read hq hx b a t c at' ac tc sites j,
        phase_entry hq,phase_entry hq,phase_entry hq]
      ring
    _ = _ := by erw [stripe_sum hq hx b d y long,on_bit hx b y short]; ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
end
