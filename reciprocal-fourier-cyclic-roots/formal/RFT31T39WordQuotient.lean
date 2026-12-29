module

public import RFT31T39WordStatement
public import RFT31ChannelsBasis

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

variable {ω u ξ : ℂ} {d : Bool} {w P : Time → ℂ}

theorem digitSmall : ∀ d : Bool, ∀ j : Time, digit d j < 3 := by decide

theorem thirdBasis (hu : IsPrimitiveRoot u 3) {m : ℕ} (hm : m < 3) :
    u ^ m = (term₀ m : ℂ) + (term₁ m : ℂ)*u := by
  have h : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases h with rfl|rfl|rfl <;> norm_num [term₀,term₁]
  linear_combination quadratic hu

theorem shiftPhase (hu : IsPrimitiveRoot u 3) (d : Bool) (h j : Time) :
    source d u (j+h) / source d u j =
      (term₀ (shift d h j) : ℂ) + (term₁ (shift d h j) : ℂ)*u := by
  have hd := digitSmall d j
  have hb : digit d j ≤ digit d (j+h) + 3 := by omega
  have he : shift d h j < 3 := Nat.mod_lt _ (by decide)
  rw [← thirdBasis hu he,shift,CongruenceTorus.periodic hu.pow_eq_one,
    source,source,div_eq_iff (pow_ne_zero _ (hu.ne_zero (by decide))),← pow_add,
    Nat.sub_add_cancel hb,pow_add,hu.pow_eq_one,mul_one]

theorem readParts (hu : IsPrimitiveRoot u 3) (d : Bool) (h : Time) :
    period (source d u) h = ((parts d h).1 : ℂ) + ((parts d h).2 : ℂ)*u := by
  simp only [period,shiftPhase hu,Finset.sum_add_distrib,← Finset.sum_mul,
    Int.cast_sum]

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word
