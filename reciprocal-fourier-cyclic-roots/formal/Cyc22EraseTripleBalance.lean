module

import Cyc22EraseNarrowAdjacent
public import Cyc22EraseTripleRear
public import Cyc22ErasePinRead

public section

/- Restore the reversed input and the signed light output at the true Pin.value. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Triple
open scoped BigOperators Classical
open RadialBlock

attribute [local irreducible] roster

variable {i : Index} {q : ℂ} {z : G → ℂ}

theorem reversed (hq : IsPrimitiveRoot q 22) (hz : Heavy i q z) (j : G) :
    (∑ k : G, (complex i q).m (-j) k * (complex i q).Z i k) =
      2 * ((complex i q).rear i).det * factor i q * (z j * 22) := by
  rw [← Narrow.back hq z j,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change coeff q (-j) k * (complex i q).Z i k = _
  rw [Z_read hq hz]
  ring

theorem price (hq : IsPrimitiveRoot q 22) (hz : Heavy i q z)
    (line : Lines q (A i) (V i) (h i q) (w i q)) :
    (complex i q).test i =
      44 * ((complex i q).rear i).det * factor i q * (complex i q).P i *
        Pin.value q (A i) (V i) (w i q) z := by
  let s := complex i q
  let scale := 2 * (s.rear i).det * factor i q * s.P i
  have lhs : (∑ j ∈ V i, s.r i j * (∑ k : G, s.m (-j) k * s.Z i k)) =
      22 * scale * ∑ j ∈ V i, z j / w i q j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change (complex i q).r i j * (∑ k : G,
        (complex i q).m (-j) k * (complex i q).Z i k) =
      22 * (2 * ((complex i q).rear i).det * factor i q * (complex i q).P i) * (z j / w i q j)
    rw [reversed hq hz,readR line hj]
    simp only [div_eq_mul_inv]
    ring
  have rhs : (∑ k ∈ (A i)ᶜ, s.f i k * s.Z i k) =
      scale * ∑ k ∈ (A i)ᶜ, wave q z k / wave q (w i q) k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    change (complex i q).f i k * (complex i q).Z i k =
      (2 * ((complex i q).rear i).det * factor i q * (complex i q).P i) *
        (wave q z k / wave q (w i q) k)
    rw [Z_read hq hz,readF line hk]
    simp only [div_eq_mul_inv]
    ring
  change s.test i = 44 * (s.rear i).det * factor i q * s.P i * Pin.value q (A i) (V i) (w i q) z
  unfold Data.test Pin.value
  rw [lhs,rhs]
  change 22 * (2 * (s.rear i).det * factor i q * s.P i) * (∑ j ∈ V i, z j / w i q j) -
    22 * ((2 * (s.rear i).det * factor i q * s.P i) *
      (∑ k ∈ (A i)ᶜ, wave q z k / wave q (w i q) k)) = _
  ring

theorem of_nonzero (i : Index) (q : ℂ) (hq : IsPrimitiveRoot q 22)
    (mark : ∀ k, At i k) (paid : (complex i q).test i ≠ 0) :
    Radial q (A i) (V i) := by
  have line := lines hq i mark
  have live := Dihedral.at_rows hq (sizes i).1 (sizes i).2 line
  let k : ↥(roster q) := ⟨(A i,V i),(member q (A i) (V i)).mpr live⟩
  let I : ↥(A i) := ⟨p₀ i,(doubled i).1⟩
  let L : ↥(V i) := ⟨pin i,(selected i).2.2.1⟩
  obtain ⟨p,⟨fixed,cmp⟩,_⟩ := Pin.original hq k line I L
  let z := RadialBlock.fill q (V i) (h i q) p
  have hz : Heavy i q z := by
    refine ⟨?_,Dihedral.pin_heavy line fixed⟩
    change RadialBlock.fill q (V i) (h i q) p (pin i) = 0
    rw [RadialBlock.fill,dite_eq_left (selected i).2.2.1]
    exact fixed.1
  apply cmp.mpr
  intro bad
  apply paid
  change Pin.value q (A i) (V i) (w i q) z = 0 at bad
  rw [price hq hz line,bad,mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Triple
end
