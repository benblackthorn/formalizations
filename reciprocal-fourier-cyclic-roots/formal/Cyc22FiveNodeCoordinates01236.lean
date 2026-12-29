module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.VecNotation

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open scoped BigOperators

section
variable {R : Type*} [CommRing R]

/-- The actual ordered 0,1,2,3,4 monomial matrix. -/
@[expose] def vand5 (r : Fin 5 → R) : Matrix (Fin 5) (Fin 5) R :=
  fun i j => (r i)^j.val

/-- Coordinates of the sixth power after reducing to the five-term basis. -/
@[expose] def powerSix (A B K L : R) : Fin 5 → R := ![0,L,-K,B,-A]

end

end RF.CyclicRootRoles.At22.ZeroRepeat
