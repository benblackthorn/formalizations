module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation


public section

/- Independent finite checks. Neither trace, basis nor
seed identification is assumed proven by these four literal blocks. -/
namespace BHP3Minor

/-- Residue field for the specialization of the fifth root at three. -/
abbrev F := ZMod 11
/-- Three-by-three matrices for the commutator test modulo eleven. -/
abbrev Block := Matrix (Fin 3) (Fin 3) F

-- A = 2 B₁, B = 2 B₂. Each column keeps ordered positions (0,1), (0,2).

-- Keep the inverse visible rather than relying on a primality instance.

/- Coordinates for the Fourier minors in Proposition 3.
e₀,e₁,e₂,e₃ are its origin-one columns v_B(k,j) in bit order 00,01,10,11,
with phase ζ^(−kX−jY), X=3α+4β, Y=2α+4β. The XY covector ν=(k,j)
represents λ=ν[[3,4],[2,4]] in the original (α,β) dual.
X,Y below: ν=(1,0), λ=(3,4), basis (e₀−e₁,e₂,e₃).
U,V below: ν=(3,1), λ=(1,1), basis (e₀+e₃,e₁,e₂).
These blocks use ζ↦3 and the second letter exponent 2⁻¹=3 in F₅.
The special block is a restriction from the Gaussian matrix entries, not an
assumption that a physical stabilizer has no translation phase. -/

/-- First specialized triple block in the noncommutation test. -/
@[expose] def X : Block := !![0,5,-3; 10,3,4; -6,4,9]
/-- Second specialized triple block in the noncommutation test. -/
@[expose] def Y : Block := !![0,4,-5; 8,5,9; -10,9,3]

-- Inverting the scaled matrix is not the same as scaling the inverse letter.

end BHP3Minor
