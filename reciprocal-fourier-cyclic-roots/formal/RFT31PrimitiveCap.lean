module

public import RFT31PrimitiveSum
public import RFT31PrimitiveBound
import Mathlib.Basic.Complex.BigOperators

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

variable {P : Finset (ZMod n)}

theorem Excursion.cap (H : Excursion ω B x v P) (hω : IsPrimitiveRoot ω n)
    (ha : fixedOrder A 3) (hb : fixedOrder B 3) (hm : mating A B) (h0 : 0 ∉ P) :
    n * (occupied v).card ≤ (tones ω v).card * (2*(n+1)) := by
  have he : ((n * (occupied v).card : ℕ) : ℝ) ≤
      (((tones ω v).card * (2*(n+1)) : ℕ) : ℝ) := by
    rw [← Complex.natCast_re,← H.subtotal hω, Complex.re_sum, Nat.cast_mul]
    have hu : ∀ k ∈ tones ω v, (profile ω B k).re ≤ ((2*(n+1) : ℕ) : ℝ) :=
      fun k hk => budget hω ha hb hm (fun h => h0 (h ▸ H.confined hk))
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hu
  exact_mod_cast he

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
