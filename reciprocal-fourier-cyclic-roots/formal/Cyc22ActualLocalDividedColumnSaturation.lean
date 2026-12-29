module

public import Cyc22ActualLocalDividedBinomialColumns

public section

/-! Saturation of the span of the ordered divided columns. Their local evaluation matrix on any
equally long injective list of sites reduces to the ordinary Vandermonde matrix. Nonzero residue
makes the determinant a unit even for a general localized element, not just a mapped base
element. Solving on those sites over the local ring and comparing the same unit matrix over the
ambient field gives integral coordinates. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
attribute [local instance] c22MatchedCyclotomic11ResidueIdeal_isPrime

theorem c22MatchedCyclotomic11Local_isUnit_of_residue_ne_zero (q : C22ProjectiveRoot)
    (x : C22MatchedCyclotomic11AtResiduePrime q)
    (hx : c22MatchedCyclotomic11LocalResidueMap q x ≠ 0) : IsUnit x := by
  obtain ⟨a, d, hd⟩ :=
    IsLocalization.exists_mk'_eq (c22MatchedCyclotomic11ResidueIdeal q).primeCompl x
  have hMul : x * c22MatchedCyclotomic11ToLocalRing q d =
      c22MatchedCyclotomic11ToLocalRing q a := by
    rw [← hd]
    exact IsLocalization.mk'_spec (C22MatchedCyclotomic11AtResiduePrime q) a d
  have hDen : IsUnit (c22MatchedCyclotomic11ToLocalRing q d) :=
    IsLocalization.map_units (C22MatchedCyclotomic11AtResiduePrime q) d
  have hDenRes : c22MatchedCyclotomic11LocalResidueMap q
      (c22MatchedCyclotomic11ToLocalRing q d) ≠ 0 :=
    (hDen.map (c22MatchedCyclotomic11LocalResidueMap q)).ne_zero
  have hNumRes : c22MatchedCyclotomic11ResidueMap q a ≠ 0 := by
    intro ha
    apply mul_ne_zero hx hDenRes
    rw [← map_mul, hMul, c22MatchedCyclotomic11LocalResidueMap_algebraMap, ha]
  have hOutside : a ∈ (c22MatchedCyclotomic11ResidueIdeal q).primeCompl := by
    apply Ideal.mem_primeCompl_iff.mpr
    intro ha
    apply hNumRes
    apply RingHom.mem_ker.mp
    rwa [c22MatchedCyclotomic11ResidueMap_ker]
  have hNum := (IsLocalization.AtPrime.isUnit_to_map_iff
    (C22MatchedCyclotomic11AtResiduePrime q) (c22MatchedCyclotomic11ResidueIdeal q) a).2 hOutside
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hNum
  refine isUnit_iff_exists_inv.mpr ⟨c22MatchedCyclotomic11ToLocalRing q d * b, ?_⟩
  rw [← mul_assoc, hMul, hb]

/-- The row index is the literal evaluation site and the column
index is the moment degree, preserving each supplied order. -/
def c22LocalDividedColumnEvalMatrix (q : C22ProjectiveRoot) {k : ℕ}
    (v : Fin k → ZMod 11) (hv : Function.Injective v) (t : Fin k → ZMod 11) :
    Matrix (Fin k) (Fin k) (C22MatchedCyclotomic11AtResiduePrime q) :=
  Matrix.of fun i d => (c22LocalDividedBinomialColumn q v hv d).value (t i)

theorem c22LocalDividedColumnEvalMatrix_residue (q : C22ProjectiveRoot) {k : ℕ}
    (v : Fin k → ZMod 11) (hv : Function.Injective v) (t : Fin k → ZMod 11) :
    (c22MatchedCyclotomic11LocalResidueMap q).mapMatrix (c22LocalDividedColumnEvalMatrix q v hv t) =
      Matrix.vandermonde t := by
  apply Matrix.ext
  intro i d
  change c22MatchedCyclotomic11LocalResidueMap q
    ((c22LocalDividedBinomialColumn q v hv d).value (t i)) = (t i) ^ d.val
  exact ((c22LocalDividedBinomialColumn q v hv d).word_eq_and_residue (t i)).2

theorem c22LocalDividedColumnEvalMatrix_isUnit (q : C22ProjectiveRoot) {k : ℕ}
    (v : Fin k → ZMod 11) (hv : Function.Injective v)
    (t : Fin k → ZMod 11) (ht : Function.Injective t) :
    IsUnit (c22LocalDividedColumnEvalMatrix q v hv t) := by
  apply (c22LocalDividedColumnEvalMatrix q v hv t).isUnit_iff_isUnit_det.2
  apply c22MatchedCyclotomic11Local_isUnit_of_residue_ne_zero q
  rw [(c22MatchedCyclotomic11LocalResidueMap q).map_det, c22LocalDividedColumnEvalMatrix_residue]
  exact Matrix.det_vandermonde_ne_zero_iff.2 ht

/-- Saturation for the literal divided-column span. In addition to the
integral coordinate witnesses we record their residue monomial formula. -/
theorem c22Local_dividedColumnSpan_saturated (q : C22ProjectiveRoot) {k : ℕ}
    (v : Fin k → ZMod 11) (hv : Function.Injective v)
    (t : Fin k → ZMod 11) (ht : Function.Injective t)
    {K : Type*} [Field K] (f : C22MatchedCyclotomic11AtResiduePrime q →+* K)
    (hf : Function.Injective f) (w : ZMod 11 → C22MatchedCyclotomic11AtResiduePrime q)
    (a : Fin k → K)
    (hSpan : ∀ x, f (w x) =
      ∑ d : Fin k, f ((c22LocalDividedBinomialColumn q v hv d).value x) * a d) :
    ∃ b : Fin k → C22MatchedCyclotomic11AtResiduePrime q,
      (∀ d, f (b d) = a d) ∧
      (∀ x, w x = ∑ d : Fin k, (c22LocalDividedBinomialColumn q v hv d).value x * b d) ∧
      (∀ x, c22MatchedCyclotomic11LocalResidueMap q (w x) =
        ∑ d : Fin k, x ^ d.val * c22MatchedCyclotomic11LocalResidueMap q (b d)) := by
  let E := c22LocalDividedColumnEvalMatrix q v hv t
  have hE : IsUnit E := c22LocalDividedColumnEvalMatrix_isUnit q v hv t ht
  have hOnto : Function.Surjective E.mulVec := Matrix.mulVec_surjective_iff_isUnit.2 hE
  obtain ⟨b, hb⟩ := hOnto (fun i => w (t i))
  have hFK : IsUnit (f.mapMatrix E) := hE.map (f.mapMatrix (m := Fin k))
  have hSame : (f.mapMatrix E).mulVec (fun d => f (b d)) = (f.mapMatrix E).mulVec a := by
    funext i
    calc
      _ = f (E.mulVec b i) := (f.map_mulVec E b i).symm
      _ = f (w (t i)) := congrArg f (congrFun hb i)
      _ = ∑ d : Fin k, f ((c22LocalDividedBinomialColumn q v hv d).value (t i)) * a d := hSpan (t i)
      _ = _ := rfl
  have hBA : (fun d => f (b d)) = a := (Matrix.mulVec_injective_iff_isUnit.2 hFK) hSame
  have hCoeff (d : Fin k) : f (b d) = a d := congrFun hBA d
  have hWord (x : ZMod 11) :
      w x = ∑ d : Fin k, (c22LocalDividedBinomialColumn q v hv d).value x * b d := by
    apply hf
    simpa only [map_sum, map_mul, hCoeff] using hSpan x
  refine ⟨b, hCoeff, hWord, fun x => ?_⟩
  rw [hWord x, map_sum]
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [map_mul, ((c22LocalDividedBinomialColumn q v hv d).word_eq_and_residue x).2]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
