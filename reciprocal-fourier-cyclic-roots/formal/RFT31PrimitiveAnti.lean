module

public import RFT31PrimitiveBlock
public import RFT31AmplitudeFrequency

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

variable {P : Finset (ZMod n)}

/-- Translation by the middle index negates every letter. -/
@[expose] def alternatingHalf (v : ZMod n → ℂ) :=
  ∀ j, v (j + middle n) = -v j

omit [NeZero n] in
theorem midpoint_cancel (hn : n = n/2*2) : middle n + middle n = 0 := by
  rw [middle,← Nat.cast_add,show n/2+n/2 = n by omega,ZMod.natCast_self]

omit [NeZero n] in
theorem midpoint_both (hn : n = n/2*2) : -middle n = middle n := by
  refine add_left_cancel (show middle n + -middle n = middle n + middle n from ?_)
  rw [add_neg_cancel,midpoint_cancel hn]

theorem midpoint_char (hω : IsPrimitiveRoot ω n) (hn : n = n/2*2) (k : ZMod n) :
    character ω k (middle n) = (-1 : ℂ)^(k.val % 2) := by
  rw [character_flip,character,midpoint_phase hω hn,periodic (show (-1 : ℂ)^2 = 1 by ring)]

theorem Excursion.anti (H : Excursion ω B x v P) (hω : IsPrimitiveRoot ω n)
    (hn : n = n/2*2) (hp : ∀ k ∈ P, k.val % 2 = 1) : alternatingHalf v := by
  intro j
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0)
  rw [mul_neg,← dual hω v,← dual hω v,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : transform ω v k = 0
  · rw [hk,mul_zero,mul_zero,neg_zero]
  have ht := hp k (H.confined (sounded.mpr hk))
  rw [neg_add_rev,add_comm (-middle n),midpoint_both hn,character_add hω,
    midpoint_char hω hn,ht,pow_one]
  ring

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
