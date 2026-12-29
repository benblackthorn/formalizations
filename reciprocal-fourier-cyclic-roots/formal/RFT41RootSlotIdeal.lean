module

public import RFT41RootSlots

public section

/- Literal equations in any commutative complex algebra. D=Set.univ
   retains the whole differential; D={i | i ≠ 0} drops the anchor
   derivative only. The time-0 inverse equation remains present. -/
noncomputable section
namespace RF.T41.RootSlots

variable {n : ℕ} [NeZero n]

/-- Indices of the anchor, time and frequency inverses and selected derivative equations. -/
inductive Row (D : Set (ZMod n)) where
  | anchor
  | time (i : ZMod n)
  | freq (j : ZMod n)
  | deriv (i : D)

variable {R : Type*} [CommRing R] [Algebra ℂ R]
variable (D : Set (ZMod n)) {q : ℂ} {a b : ℕ}

/-- Evaluate the indicated row of the normalized cyclic system. -/
@[expose] def equation (z : ℂ) (x y t : ZMod n → R) : Row D → R
  | .anchor => x 0 - 1
  | .time i => x i * y i - 1
  | .freq j => frequency z x j * t j - 1
  | .deriv i => tangent z y t i.val

end RF.T41.RootSlots
