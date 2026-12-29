module

import RFT31FifthScalar
public import RFT31HalfStatement
public import RFT31GraphFourier

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t ω : ℂ} {i : Fin 29} {b : Bool} {p m r : ℕ}

open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth renaming flipped → zflip

theorem shore_power (p : ℕ) (u t : ℂ) (a : ℕ) (j : Label) :
    shore p u t j ^ a = shore p (u^a) (t^a) j := by
  rw [shore, original, start, mul_pow, pow_flip u, zflip]

theorem shore_order (p : ℕ) {N : ℕ} (hu : u^N = 1) (ht : t^N = 1) (j : Label) :
    shore p u t j ^ N = 1 := by
  rw [shore_power, hu, ht, shore, original, start, one_pow, one_zpow, one_mul]

/-- Sum of lag values over the first parameter samples. -/
noncomputable abbrev batch (p : ℕ) (u : ℂ) (v : ℕ → ℂ) (d : ℕ) (h : Label) :=
  ∑ j ∈ Finset.range d, lag (shore p u (v j)) h

/-- Sum of selected Fourier coefficients of the given word. -/
noncomputable abbrev obs (ω : ℂ) (S : Finset Label) (x : Label → ℂ) : ℂ :=
  ∑ k ∈ S, transform ω x k

/-- Masked Fourier sum of the lag sequence of a starting strand. -/
noncomputable abbrev subtotal (S : Finset Label) (p : ℕ) (u ω t : ℂ) : ℂ :=
  obs ω S (lag (shore p u t))

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
