module

public import BHT11ClockDetect


public section

/- H and ξ are the actual inputs throughout. This is the reindexing
   of one outside clock versus one clock in each factor. -/
noncomputable section

namespace Butson.ClockPlacement
open Butson.PrimeClock Butson.FourierLetter

variable {I : Type}

/-- One Fourier factor of order `q` attached to the entire matrix `H`. -/
@[expose] def attachClock (q : ℕ) (ξ : ℂ) (H : Matrix I I ℂ) :
    Matrix (I × ZMod q) (I × ZMod q) ℂ :=
  Matrix.of fun x y => H x.1 y.1 * tone ξ (x.2*y.2)

variable (q : ℕ) [NeZero q] (ξ : ℂ)

variable [Fintype I]

end Butson.ClockPlacement
