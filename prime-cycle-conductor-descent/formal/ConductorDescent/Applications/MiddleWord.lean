module

public import ConductorDescent.Applications.MotionHat

/-!
# The linear expression in time coordinates

Time reversal implements the involution on characters.
With m denoting a parity class and p its middle level,
the test is linear in the other middle level q.
-/

public section

namespace ConductorDescent.MiddleMasks

open Motion

/-- The two mixed products, added in opposite orders. -/
@[expose]
def trace (m p : ResidueWord) : ResidueWord :=
  convolution p (backward m) + convolution m (backward p)

/-- Norm of m−p minus that of m, after expansion. -/
@[expose]
def gap (m p : ResidueWord) : ResidueWord :=
  convolution p (backward p) - trace m p

/-- Coefficient multiplying the unknown middle word. -/
@[expose]
def slope (m p : ResidueWord) : ResidueWord :=
  convolution (gap m p) (backward p)

/-- Known term of the linear condition. -/
@[expose]
def bias (m p : ResidueWord) : ResidueWord :=
  convolution (gap m p) (trace m p) +
    convolution (convolution m (backward m)) (convolution p (backward p))

/-- The affine expression whose nonprincipal transforms must vanish. -/
@[expose]
def residual (m p q : ResidueWord) : ResidueWord :=
  convolution q (slope m p) + bias m p

/-- No variation in the residual word. -/
@[expose]
def Steady (m p q : ResidueWord) : Prop :=
  ∀ t, residual m p q t = residual m p q 1

end ConductorDescent.MiddleMasks
