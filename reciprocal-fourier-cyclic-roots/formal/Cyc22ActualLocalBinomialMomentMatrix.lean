module

public import Cyc22ActualMatchedCyclotomic11Residue
public import Cyc22F11BinomialMomentMatrix
public import RFC14AtPrimeResidueLocalization

public section

/-! The ordered binomial moment matrix over the matched ring of integers and its lift to the
localization at the actual residue prime. Reduction preserves the literal degree row j and
literal exponent column i. The nonzero F11 determinant puts the integral determinant outside the
prime, so its image is a unit in the localization, not a unit assertion in the global ring of
integers. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
attribute [local instance] c22MatchedCyclotomic11ResidueIdeal_isPrime

/-- Localization of the cyclotomic integers at the matched residue ideal. -/
abbrev C22MatchedCyclotomic11AtResiduePrime (q : C22ProjectiveRoot) :=
  Localization.AtPrime (c22MatchedCyclotomic11ResidueIdeal q)

/-- Residue homomorphism extending the cyclotomic reduction to the local ring. -/
@[expose] def c22MatchedCyclotomic11LocalResidueMap (q : C22ProjectiveRoot) :
    C22MatchedCyclotomic11AtResiduePrime q →+* ZMod 11 :=
  Legendre.Kary.Signed.Cyclic14Cut.atPrimeResidueLift
    (c22MatchedCyclotomic11ResidueIdeal q) (c22MatchedCyclotomic11ResidueMap q)
    (c22MatchedCyclotomic11ResidueMap_ker q)

@[simp] theorem c22MatchedCyclotomic11LocalResidueMap_algebraMap (q : C22ProjectiveRoot)
    (a : C22MatchedCyclotomic11Integers) :
    c22MatchedCyclotomic11LocalResidueMap q
      (algebraMap C22MatchedCyclotomic11Integers (C22MatchedCyclotomic11AtResiduePrime q) a) =
        c22MatchedCyclotomic11ResidueMap q a :=
  (Legendre.Kary.Signed.Cyclic14Cut.atPrimeResidueLift_spec
    (c22MatchedCyclotomic11ResidueIdeal q) (c22MatchedCyclotomic11ResidueMap q)
    (c22MatchedCyclotomic11ResidueMap_ker q)).1 a

/-- Matrix of binomial coefficients of the site representatives over cyclotomic integers. -/
def c22IntegralBinomialMomentMatrix {k : ℕ} (v : Fin k → ZMod 11) :
    Matrix (Fin k) (Fin k) C22MatchedCyclotomic11Integers :=
  Matrix.of fun j i => ((v i).val.choose j.val : C22MatchedCyclotomic11Integers)

/-- Binomial moment matrix mapped into the localized coefficient ring. -/
@[expose] def c22LocalBinomialMomentMatrix (q : C22ProjectiveRoot) {k : ℕ} (v : Fin k → ZMod 11) :
    Matrix (Fin k) (Fin k) (C22MatchedCyclotomic11AtResiduePrime q) :=
  (algebraMap C22MatchedCyclotomic11Integers
    (C22MatchedCyclotomic11AtResiduePrime q)).mapMatrix (c22IntegralBinomialMomentMatrix v)

@[simp] theorem c22LocalBinomialMomentMatrix_apply (q : C22ProjectiveRoot)
    {k : ℕ} (v : Fin k → ZMod 11) (j i : Fin k) :
    c22LocalBinomialMomentMatrix q v j i =
      ((v i).val.choose j.val : C22MatchedCyclotomic11AtResiduePrime q) := by
  change (algebraMap C22MatchedCyclotomic11Integers
    (C22MatchedCyclotomic11AtResiduePrime q))
      ((v i).val.choose j.val : C22MatchedCyclotomic11Integers) = _
  exact map_natCast _ _

theorem c22IntegralBinomialMomentMatrix_residue (q : C22ProjectiveRoot)
    {k : ℕ} (v : Fin k → ZMod 11) :
    (c22MatchedCyclotomic11ResidueMap q).mapMatrix (c22IntegralBinomialMomentMatrix v) =
      c22F11BinomialMomentMatrix v := by
  apply Matrix.ext
  intro j i
  change c22MatchedCyclotomic11ResidueMap q
    ((v i).val.choose j.val : C22MatchedCyclotomic11Integers) = ((v i).val.choose j.val : ZMod 11)
  exact map_natCast _ _

theorem c22IntegralBinomialMomentMatrix_det_residue (q : C22ProjectiveRoot)
    {k : ℕ} (v : Fin k → ZMod 11) :
    c22MatchedCyclotomic11ResidueMap q (c22IntegralBinomialMomentMatrix v).det =
      (c22F11BinomialMomentMatrix v).det := by
  rw [(c22MatchedCyclotomic11ResidueMap q).map_det, c22IntegralBinomialMomentMatrix_residue]

theorem c22IntegralBinomialMomentMatrix_det_not_mem_prime (q : C22ProjectiveRoot)
    {k : ℕ} (v : Fin k → ZMod 11) (hDistinct : Function.Injective v) :
    (c22IntegralBinomialMomentMatrix v).det ∉ c22MatchedCyclotomic11ResidueIdeal q := by
  intro hMem
  have hKer : (c22IntegralBinomialMomentMatrix v).det ∈
      RingHom.ker (c22MatchedCyclotomic11ResidueMap q) := by
    simpa only [c22MatchedCyclotomic11ResidueMap_ker] using hMem
  apply c22F11_binomialMomentMatrix_det_ne_zero v hDistinct
  rw [← c22IntegralBinomialMomentMatrix_det_residue q v]
  exact RingHom.mem_ker.mp hKer

theorem c22LocalBinomialMomentMatrix_det_eq_map (q : C22ProjectiveRoot)
    {k : ℕ} (v : Fin k → ZMod 11) :
    (c22LocalBinomialMomentMatrix q v).det =
      algebraMap C22MatchedCyclotomic11Integers (C22MatchedCyclotomic11AtResiduePrime q)
        (c22IntegralBinomialMomentMatrix v).det :=
  ((algebraMap C22MatchedCyclotomic11Integers (C22MatchedCyclotomic11AtResiduePrime q)).map_det
    (c22IntegralBinomialMomentMatrix v)).symm

theorem c22LocalBinomialMomentMatrix_det_isUnit (q : C22ProjectiveRoot)
    {k : ℕ} (v : Fin k → ZMod 11) (hDistinct : Function.Injective v) :
    IsUnit (c22LocalBinomialMomentMatrix q v).det := by
  rw [c22LocalBinomialMomentMatrix_det_eq_map]
  exact (IsLocalization.AtPrime.isUnit_to_map_iff
    (C22MatchedCyclotomic11AtResiduePrime q) (c22MatchedCyclotomic11ResidueIdeal q)
    (c22IntegralBinomialMomentMatrix v).det).2
      (Ideal.mem_primeCompl_iff.mpr
        (c22IntegralBinomialMomentMatrix_det_not_mem_prime q v hDistinct))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
