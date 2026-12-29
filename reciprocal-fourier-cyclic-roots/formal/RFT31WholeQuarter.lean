module

public import RFT31WholeOther

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

theorem quarter_step (hω : IsPrimitiveRoot ω 20) :
    character ω (5 : ZMod 20) 1 ^ 2 = -1 ∧
    character ω (15 : ZMod 20) 1 = -character ω (5 : ZMod 20) 1 := by
  have h : ω^10 = -1 := by
    have hu := midpoint_phase hω rfl
    rwa [show (middle 20).val = 10 by decide] at hu
  rw [character,character, show (5 : ZMod 20).val = 5 by decide,
    show (15 : ZMod 20).val = 15 by decide,show (1 : ZMod 20).val = 1 by decide,
    pow_one,pow_one,← pow_mul]
  refine ⟨h,?_⟩
  rw [show 15 = 10+5 from rfl,pow_add,h,neg_mul,one_mul]

theorem quarter_expand {i : ℂ} (hi : i^2 = -1) (j : ZMod 20) :
    i ^ j.val = (quarterReal j : ℂ) + i * (quarterImag j : ℂ) ∧
    (-i) ^ j.val = (quarterReal j : ℂ) - i * (quarterImag j : ℂ) := by
  have hv : i^4 = 1 := by
    rw [show 4 = 2*2 from rfl,pow_mul,hi]
    norm_num
  have hn : (-i)^2 = -1 := by rw [neg_sq,hi]
  have hw : (-i)^4 = 1 := by
    rw [show 4 = 2*2 from rfl,pow_mul,hn]
    norm_num
  rw [← periodic hv j.val,← periodic hw j.val]
  unfold quarterReal quarterImag
  rcases (show j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨
    j.val % 4 = 3 by omega) with h|h|h|h
  · norm_num [h]
  · norm_num [h]
  · norm_num [h,hn,hi]
  · rw [h,show 3 = 2+1 from rfl,pow_succ i 2,pow_succ (-i) 2,hn,hi]
    norm_num

theorem quarter_character (hω : IsPrimitiveRoot ω 20) (j : ZMod 20) :
    character ω 5 j = (quarterReal j : ℂ) +
      character ω (5 : ZMod 20) 1 * (quarterImag j : ℂ) ∧
    character ω 15 j = (quarterReal j : ℂ) -
      character ω (5 : ZMod 20) 1 * (quarterImag j : ℂ) := by
  have h (k : ZMod 20) : character ω k j = character ω k 1 ^ j.val := by
    rw [character,character,show (1 : ZMod 20).val = 1 by decide,pow_one]
  obtain ⟨hi,hf⟩ := quarter_step hω
  rw [h 5,h 15,hf]
  exact quarter_expand hi j

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
