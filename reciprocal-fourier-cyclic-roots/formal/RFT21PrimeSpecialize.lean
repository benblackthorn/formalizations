module

public import RFT21PrimePascal
public import RFT21PrimeNewton
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.RootsOfUnity.Minpoly
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Complex.Basic

public section

/- The only specialization is the integer Newton determinant,
   not the original Fourier determinant before division. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Prime
open Polynomial
open scoped Classical

variable {p k : ℕ} [hp : Fact p.Prime] {ζ : ℂ}

theorem reduce_at_one (hζ : IsPrimitiveRoot ζ p) (P : ℤ[X])
    (z : aeval ζ P = 0) : aeval (1 : ZMod p) P = 0 := by
  have divides : cyclotomic p ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly hζ hp.out.pos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.out.pos) z
  obtain ⟨Q,e⟩ := divides
  rw [e,map_mul,cyclotomic_prime,map_sum]
  simp

/-- Monomial nodes from the exponent list, continued by one. -/
@[expose] def nodes (b : Fin k → ℕ) (i : ℕ) : ℤ[X] :=
  if h : i < k then X^(b ⟨i,h⟩) else 1

theorem node_power (b : Fin k → ℕ) (i : Fin k) (z : ℂ) :
    aeval z (nodes b i.val) = z^(b i) := by simp [nodes,i.isLt]

theorem node_one (b : Fin k → ℕ) (i : ℕ) :
    aeval (1 : ZMod p) (nodes b i) = 1 := by
  by_cases h : i < k <;> simp [nodes,h]

/-- Matrix of monomial divided differences on successive node prefixes. -/
@[expose] def newton (a b : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℤ[X] :=
  Matrix.of fun i j => H (nodes b) (a j) i.val (nodes b i.val)

theorem divided_det (hζ : IsPrimitiveRoot ζ p)
    (a b : Fin k → ℕ) (ha : Function.Injective a) (small : ∀ j, a j < p) :
    ((aeval ζ : ℤ[X] →ₐ[ℤ] ℂ).mapMatrix (newton a b)).det ≠ 0 := by
  have dist : Function.Injective (fun j => (a j : ZMod p)) := by
    intro i j e
    exact ha ((ZMod.val_natCast_of_lt (small i)).symm.trans
      ((congrArg ZMod.val e).trans (ZMod.val_natCast_of_lt (small j))))
  have good : ((aeval (1 : ZMod p) : ℤ[X] →ₐ[ℤ] ZMod p).mapMatrix (newton a b)).det ≠ 0 := by
    apply pascal a dist
    intro i j
    exact at_one (nodes b) (node_one (p:=p) b) (a j) i.val
  intro zero
  rw [← AlgHom.map_det] at zero
  have dead := reduce_at_one hζ (newton a b).det zero
  rw [AlgHom.map_det] at dead
  exact good dead

end Prime
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
