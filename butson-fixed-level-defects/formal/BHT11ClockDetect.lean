module

public import BHT11ClockLane

public section

/-! Equality only on the displayed ansatz. The unit v is the
reduction of the SAME u; the tested vector is never powered. -/
noncomputable section
namespace Butson.PrimeClock

variable {I : Type} {q p r : ℕ} [NeZero q] [NeZero p] {ξ : ℂ}

/-- Tensor a seed with the character matrix of the prime residue word space. -/
@[expose] def paired (H : Matrix I I ℂ) (ξ : ℂ) : Matrix (I × Word p r) (I × Word p r) ℂ :=
  Matrix.of fun x y => H x.1 y.1 * wave ξ x.2 y.2

variable [Fintype I]

end Butson.PrimeClock
end
