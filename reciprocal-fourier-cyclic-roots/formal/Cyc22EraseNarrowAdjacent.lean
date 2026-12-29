module

import Cyc22EraseFourWave
public import Cyc22EraseNarrowWeights

public section

/- F² = 22 J. The shift by 11 negates precisely the odd physical columns. -/
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.RadialBlock
  renaming double_at → twice_at
open Cyc22.Shared93 renaming half → minus

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow
open scoped BigOperators Classical
open RadialBlock
variable {i : Index} {q : ℂ}

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
  renaming reduce → residue

theorem raw_flip : ∀ k j : G,
    ((buddy k).val*j.val)%22 =
      (k.val*j.val + if j.val%2=1 then 11 else 0)%22 := by decide

theorem flip (hq : IsPrimitiveRoot q 22) (k j : G) :
    coeff q (buddy k) j = if j.val%2=1 then -(coeff q k j) else coeff q k j := by
  rw [original_entry,original_entry]
  change q^((buddy k).val*j.val) =
    if j.val%2=1 then -(q^(k.val*j.val)) else q^(k.val*j.val)
  rw [residue hq ((buddy k).val*j.val),raw_flip k j,← residue hq,pow_add]
  by_cases he : j.val%2=1
  · simp [he,minus hq]
  · simp [he]

theorem key_zero (q : ℂ) (j : G) : coeff q 0 j = 1 := by
  rw [original_entry]
  change q^((0 : G).val*j.val) = 1
  rw [show (0 : G).val = 0 by decide,Nat.zero_mul,pow_zero]

theorem difference (hq : IsPrimitiveRoot q 22) (z : G → ℂ) (D : ℂ) (k : G) :
    (∑ j ∈ odd, coeff q k j * (2 * D * z j)) =
      D * (wave q z k - wave q z (buddy k)) := by
  unfold wave odd
  rw [Finset.sum_filter,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [flip hq]
  by_cases hj : j.val%2=1
  · rw [ite_eq_left hj,ite_eq_left hj]; ring
  · rw [ite_eq_right hj,ite_eq_right hj]; ring

theorem hole_entry (hq : IsPrimitiveRoot q 22) (i : Index) :
    coeff q (-(hole i)) 12 = coeff q (-(hole i)) 1 := by
  have he : ∀ t : Index,
      ((-(hole t)).val*(12 : G).val)%22 = ((-(hole t)).val*(1 : G).val)%22 := by decide
  rw [original_entry,original_entry]
  change q^((-(hole i)).val*(12 : G).val) = q^((-(hole i)).val*(1 : G).val)
  rw [residue hq ((-(hole i)).val*(12 : G).val),he i,← residue hq]

theorem back (hq : IsPrimitiveRoot q 22) (z : G → ℂ) (j : G) :
    (∑ k : G, coeff q (-j) k * wave q z k) = z j * 22 := by
  change wave q (wave q z) (-j) = _
  simpa only [neg_neg] using twice_at hq z (-j)

theorem isolate (g : G → ℂ) :
    (∑ k : G, g k) = g 1 + (g 12 + ∑ k ∈ rest, g k) := by
  have one : (1 : G) ∈ (Finset.univ : Finset G) := Finset.mem_univ _
  have two : (12 : G) ∈ (Finset.univ.erase (1 : G)) := by decide
  calc
    _ = g 1 + ∑ k ∈ (Finset.univ.erase (1 : G)), g k :=
      (Finset.add_sum_erase _ _ one).symm
    _ = _ := congrArg (g 1 + ·) (Finset.add_sum_erase _ _ two).symm

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow
end
