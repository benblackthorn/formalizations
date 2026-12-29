module

public import Order25FifthCensusStatement
public import Order25LinesTone
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Span.Defs

public section

/- The coordinate tables for the witness (true) and its zero-phase mate (false). -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair

open scoped ComplexConjugate

export LegendrePairs.Order25.FifthCensus.GapData (F phase)
/-- The zero site marks the row and column used for dephasing. -/
@[expose]
def origin : Axis := (0,0)
/-- The primary fifth root exp(2πi/5). -/
abbrev root : ℂ := LegendrePairs.Order25.Lines.fifth

/-- The permutation in fibre 4 swaps 3 and 4. All other fibres use the identity. -/
@[expose]
def port (k s : F) : F :=
  if k=4 then (if s=3 then 4 else if s=4 then 3 else s) else s

/-- The phase offset has coefficient one for the witness and zero for its mate. -/
@[expose]
def tilt (b : Bool) : F := if b then 1 else 0

/-- The witness has phase s−s³ in fibre 2 and 2s³+2s²+s in fibre 3, zero elsewhere. -/
@[expose]
def offset (s k : F) : F :=
  if k=2 then s-s^3 else if k=3 then 2*s^3+2*s^2+s else 0

/-- The exponent in profile 00001 with the cubic offset switched on or off. -/
@[expose]
def digit (b : Bool) (i j : Axis) : F :=
  i.2*j.1 + j.2*port j.1 i.1 + tilt b * offset i.1 j.1

/-- Evaluate either exceptional-profile table after scaling all exponents by u. -/
@[expose]
def board (b : Bool) (u : F) : Square := fun i j => phase (u * digit b i j)

/-- All four embeddings give a dephased Butson matrix with a row shift and both Gram identities. -/
@[expose]
def physical (b : Bool) : Prop :=
  ∀ u : F, u ≠ 0 →
    row (board b u) ∧
    (∀ j k, (∑ i, board b u i j * conj (board b u i k)) = if j=k then 25 else 0) ∧
    (∀ i, board b u i origin = 1) ∧ (∀ j, board b u origin j = 1)

variable {K : Type} [Field K]

/-- Velocities over K satisfying the first-order equations for all distinct ordered row pairs. -/
@[expose]
def eqs (σ : K →+* ℂ) (H : Square) : Set (Matrix Axis Axis K) :=
  {X | ∀ i l, i ≠ l →
    (∑ j, H i j * conj (H l j) * (σ (X i j) - σ (X l j))) = 0}

/-- The solutions after setting the velocities on row a and column d to zero. -/
@[expose]
def cut (σ : K →+* ℂ) (H : Square) (a d : Axis) : Set (Matrix Axis Axis K) :=
  {X | X ∈ eqs σ H ∧ (∀ i, X i d = 0) ∧ ∀ j, X a j = 0}

/-- The dimension over K of the full angular solution space, including rephasings. -/
@[expose]
def fullDim (σ : K →+* ℂ) (H : Square) : ℕ :=
  Module.finrank K ↥(Submodule.span K (eqs σ H))

/-- The dimension over K after fixing one row and one column of velocities. -/
@[expose]
def markDim (σ : K →+* ℂ) (H : Square) (a d : Axis) : ℕ :=
  Module.finrank K ↥(Submodule.span K (cut σ H a d))

/-- The real defect is 64. The rational defect is 16 for the witness and 40 for its mate. -/
@[expose]
def ranks (b : Bool) (a d : Axis) : Prop :=
  fullDim Complex.ofRealHom (board b 1) = 113 ∧
  fullDim (Rat.castHom ℂ) (board b 1) = (if b then 65 else 89) ∧
  markDim Complex.ofRealHom (board b 1) a d = 64 ∧
  markDim (Rat.castHom ℂ) (board b 1) a d = (if b then 16 else 40)

/-- Output i,j and input l,m; division is by the physical order. -/
@[expose]
def rectangle (H : Square) (i j l m : Axis) : ℂ :=
  H i m * H l j * conj (H i j * H l m) / 25

end LegendrePairs.Order25.FifthCensus.GapPair
end
