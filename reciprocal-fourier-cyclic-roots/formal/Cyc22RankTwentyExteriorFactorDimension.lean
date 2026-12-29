module

public import Cyc22ReducedPrimePolynomialExteriorCount
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.StdBasis

public section

/-! Common exterior factors force dimension at most one at zero quotient degree. This is the
field-linear end of the C22 width-eleven rank-twenty gap argument, not its actual normalization
input. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Residue-field word on the eleven prime sites. -/
abbrev C22RankTwentyReducedWord := ZMod 11 → ZMod 11
/-- Pair of residue words for the reduced rank-twenty channels. -/
abbrev C22RankTwentyReducedWordPair := C22RankTwentyReducedWord × C22RankTwentyReducedWord

/-- If all vectors have zero second slot and the first-slot polynomials
share the same exterior of size at least the degree bound, one actual
evaluation outside the exterior detects the whole subspace. -/
theorem c22_rankTwenty_common_exterior_finrank_le_one
    (P : Submodule (ZMod 11) C22RankTwentyReducedWordPair) (Z : Finset (ZMod 11))
    (d : ℕ) (hDegree : d ≤ Z.card) (hOutside : ∃ x : ZMod 11, x ∉ Z)
    (hRight : ∀ u : ↥P, u.val.2 = 0)
    (hPoly : ∀ u : ↥P, C22InReducedPolynomialSpace d u.val.1)
    (hZeros : ∀ (u : ↥P) (y : ZMod 11), y ∈ Z → u.val.1 y = 0) :
    Module.finrank (ZMod 11) ↥P ≤ 1 := by
  classical
  let : FiniteDimensional (ZMod 11) C22RankTwentyReducedWord :=
    Module.Finite.of_basis (Pi.basisFun (ZMod 11) (ZMod 11))
  obtain ⟨x, hx⟩ := hOutside
  let first : C22RankTwentyReducedWordPair →ₗ[ZMod 11] C22RankTwentyReducedWord :=
    LinearMap.fst (ZMod 11) C22RankTwentyReducedWord C22RankTwentyReducedWord
  let ev : ↥P →ₗ[ZMod 11] ZMod 11 :=
    ((LinearMap.proj x : C22RankTwentyReducedWord →ₗ[ZMod 11] ZMod 11).comp first).comp P.subtype
  have hKer (u : ↥P) (hu : ev u = 0) : u = 0 := by
    obtain ⟨Q, hQ, hFactor, hAt, _⟩ :=
      c22_reduced_exteriorFactor_exact_zero_count d u.val.1 (hPoly u) Z (hZeros u)
    have hConst := Polynomial.eq_C_of_natDegree_le_zero
      (show Q.natDegree ≤ 0 by omega)
    have hQAt : Q.eval x = 0 := (hAt x hx).mp hu
    have hEvalConst : Q.eval x = Q.coeff 0 := by
      calc
        _ = (Polynomial.C (Q.coeff 0)).eval x :=
          congrArg (fun p : Polynomial (ZMod 11) => p.eval x) hConst
        _ = _ := by rw [Polynomial.eval_C]
    have hCoeff : Q.coeff 0 = 0 := hEvalConst.symm.trans hQAt
    have hQZero : Q = 0 := hConst.trans (by rw [hCoeff, map_zero])
    have hLeft : u.val.1 = 0 := by
      funext y
      rw [hFactor y, hQZero, Polynomial.eval_zero, mul_zero]; rfl
    exact Subtype.ext (Prod.ext hLeft (hRight u))
  by_contra hDim
  have hLt : Module.finrank (ZMod 11) (ZMod 11) < Module.finrank (ZMod 11) ↥P := by
    rw [CommSemiring.finrank_self]
    omega
  obtain ⟨u, hu, hNonzero⟩ := ev.ker.ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := ev) hLt)
  exact hNonzero (hKer u (LinearMap.mem_ker.mp hu))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
