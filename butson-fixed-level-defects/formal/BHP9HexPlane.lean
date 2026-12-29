module

public import BHP9HexScore
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import BHP9HexRoot

public section

noncomputable section
namespace BHP9.Hexagon
open scoped ComplexConjugate

/-- Polynomial of degree at most five encoding the six signed counts. -/
@[expose] def poly6 (g : Fin 6 → ℤ) (x : ℂ) : ℂ :=
  (g 0:ℂ) + (g 1:ℂ)*x + (g 2:ℂ)*x^2 + (g 3:ℂ)*x^3 +
    (g 4:ℂ)*x^4 + (g 5:ℂ)*x^5

variable {z : ℂ}

theorem parity (hz : IsPrimitiveRoot z 12) (g : Fin 6 → ℤ) (h : poly6 g z = 0) :
    g 0=g 4 ∧ g 0= -g 2 ∧ g 1=g 5 ∧ g 1= -g 3 := by
  have h' : z^5 = z^3-z := by linear_combination z * (quartic hz)
  unfold poly6 at h
  rw [h',quartic hz] at h
  obtain ⟨a,b,c,d⟩ := independent hz (g 0-g 4) (g 1-g 5) (g 2+g 4) (g 3+g 5)
    (by push_cast; linear_combination h)
  omega

private theorem plane (hz : IsPrimitiveRoot z 12) (x y : ℤ) :
    Complex.normSq ((x:ℂ)+(y:ℂ)*z^2) = ((x^2+x*y+y^2 : ℤ) : ℝ) := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj, map_add, map_mul, map_intCast, map_intCast, reflected hz]
  push_cast
  linear_combination -(y:ℂ)^2 * (quartic hz)

theorem measured (hz : IsPrimitiveRoot z 12) (n : Fin 6 → ℤ) :
    Complex.normSq (poly6 n (z^2)) =
      (score (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) : ℝ) := by
  have h2 : (z^2)^2 = z^2-1 := by rw [← pow_mul]; exact quartic hz
  have h3 : (z^2)^3 = -1 := by rw [← pow_mul]; exact antipode hz
  have h4 : (z^2)^4 = -(z^2) := by rw [pow_succ,h3]; ring
  have h5 : (z^2)^5 = 1-z^2 := by rw [show 5 = 3+2 by decide, pow_add, h3, h2]; ring
  have h : poly6 n (z^2) =
      ((n 0-n 2-n 3+n 5 : ℤ) : ℂ) + ((n 1+n 2-n 4-n 5 : ℤ) : ℂ)*z^2 := by
    unfold poly6
    rw [h5,h4,h3,h2]
    push_cast
    ring
  rw [h]
  exact plane hz (n 0-n 2-n 3+n 5) (n 1+n 2-n 4-n 5)

end BHP9.Hexagon
