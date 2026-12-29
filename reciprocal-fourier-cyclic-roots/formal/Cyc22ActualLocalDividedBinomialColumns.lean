module

public import Cyc22ActualLocalBinomialMomentMatrix
public import Cyc22ActualCyclotomic11ResidueMoments
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Coeff

public section

/-! Solve the literal binomial moment system over the actual localization, not in the global
ring of integers and not by inverting the uniformizer. For the selector of degree d, its local
word polynomial has zero coefficients below d and coefficient one at d. The prefix argument is
repeated over the local coefficient ring: the global O-valued lemma cannot take these weights.
The local divided value has residue x^d and uses an exact polynomial factorization, not a
residue division. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] c22MatchedCyclotomic11Field

/-- Binomial moment of the local coefficients at the specified order. -/
@[expose] def c22LocalBinomialMoment (q : C22ProjectiveRoot) {k : ℕ} (v : Fin k → ZMod 11)
    (c : Fin k → C22MatchedCyclotomic11AtResiduePrime q) (m : ℕ) :
    C22MatchedCyclotomic11AtResiduePrime q :=
  ∑ i : Fin k, c i * ((v i).val.choose m : C22MatchedCyclotomic11AtResiduePrime q)

/-- Weighted binomial polynomial over the local coefficient ring. -/
def c22LocalBinomialWordPolynomial (q : C22ProjectiveRoot) {k : ℕ} (v : Fin k → ZMod 11)
    (c : Fin k → C22MatchedCyclotomic11AtResiduePrime q) :
    Polynomial (C22MatchedCyclotomic11AtResiduePrime q) :=
  ∑ i : Fin k, Polynomial.C (c i) * (1 + Polynomial.X) ^ (v i).val

theorem c22LocalBinomialWordPolynomial_coeff (q : C22ProjectiveRoot)
    {k : ℕ} (v : Fin k → ZMod 11) (c : Fin k → C22MatchedCyclotomic11AtResiduePrime q) (m : ℕ) :
    (c22LocalBinomialWordPolynomial q v c).coeff m = c22LocalBinomialMoment q v c m := by
  simp only [c22LocalBinomialWordPolynomial, c22LocalBinomialMoment, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_one_add_X_pow]

private theorem c22LocalBinomialMoment_eq_mulVec (q : C22ProjectiveRoot)
    {k : ℕ} (v : Fin k → ZMod 11) (c : Fin k → C22MatchedCyclotomic11AtResiduePrime q) (j : Fin k) :
    c22LocalBinomialMoment q v c j.val = (c22LocalBinomialMomentMatrix q v).mulVec c j := by
  simp only [c22LocalBinomialMoment, Matrix.mulVec, dotProduct,
    c22LocalBinomialMomentMatrix_apply, mul_comm]

theorem c22Local_existsBinomialMomentSelector (q : C22ProjectiveRoot)
    {k : ℕ} (v : Fin k → ZMod 11) (hDistinct : Function.Injective v) (d : Fin k) :
    ∃ c : Fin k → C22MatchedCyclotomic11AtResiduePrime q,
      ∀ j : Fin k,
        c22LocalBinomialMoment q v c j.val = (if j = d then 1 else 0) ∧
        (c22LocalBinomialWordPolynomial q v c).coeff j.val = (if j = d then 1 else 0) := by
  have hUnit : IsUnit (c22LocalBinomialMomentMatrix q v) :=
    (c22LocalBinomialMomentMatrix q v).isUnit_iff_isUnit_det.2
      (c22LocalBinomialMomentMatrix_det_isUnit q v hDistinct)
  have hOnto : Function.Surjective (c22LocalBinomialMomentMatrix q v).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.2 hUnit
  obtain ⟨c, hc⟩ := hOnto (fun j => if j = d then 1 else 0)
  refine ⟨c, fun j => ?_⟩
  have hj := (c22LocalBinomialMoment_eq_mulVec q v c j).trans (congrFun hc j)
  exact ⟨hj, (c22LocalBinomialWordPolynomial_coeff q v c j.val).trans hj⟩

/-- A single literal column. Its quotient polynomial and its weights
are both over the same localization, with degree and exponent order
the one from the given moment matrix. -/
structure C22LocalDividedBinomialColumn (q : C22ProjectiveRoot)
    {k : ℕ} (v : Fin k → ZMod 11) (d : Fin k) where
  /-- Local weights selecting the binomial moment of the specified degree. -/
  weights : Fin k → C22MatchedCyclotomic11AtResiduePrime q
  /-- Polynomial remaining after removing the selected power, with constant term one. -/
  quotientPolynomial : Polynomial (C22MatchedCyclotomic11AtResiduePrime q)
  moments : ∀ j : Fin k, c22LocalBinomialMoment q v weights j.val = (if j = d then 1 else 0)
  factorization :
    c22LocalBinomialWordPolynomial q v weights = Polynomial.X ^ d.val * quotientPolynomial
  quotient_coeff_zero : quotientPolynomial.coeff 0 = 1

theorem c22Local_dividedBinomialColumn_nonempty (q : C22ProjectiveRoot)
    {k : ℕ} (v : Fin k → ZMod 11) (hDistinct : Function.Injective v) (d : Fin k) :
    Nonempty (C22LocalDividedBinomialColumn q v d) := by
  obtain ⟨c, hc⟩ := c22Local_existsBinomialMomentSelector q v hDistinct d
  let P := c22LocalBinomialWordPolynomial q v c
  have hDvd : Polynomial.X ^ d.val ∣ P := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro m hm
    let j : Fin k := ⟨m, hm.trans d.isLt⟩
    have hj : j ≠ d := fun h => (ne_of_lt hm) (congrArg (fun z : Fin k => z.val) h)
    simpa only [ite_eq_right hj] using (hc j).2
  obtain ⟨Q, hP⟩ := hDvd
  have hOne : P.coeff d.val = 1 := by simpa only [ite_true] using (hc d).2
  have hQ : Q.coeff 0 = 1 := by
    calc
      _ = (Polynomial.X ^ d.val * Q).coeff d.val := by
        simpa only [zero_add] using (Polynomial.coeff_X_pow_mul Q d.val 0).symm
      _ = P.coeff d.val := by rw [hP]
      _ = _ := hOne
  exact ⟨⟨c, Q, fun j => (hc j).1, hP, hQ⟩⟩

/-- Choice of a local column extracting a given binomial moment at distinct sites. -/
@[expose] def c22LocalDividedBinomialColumn (q : C22ProjectiveRoot)
    {k : ℕ} (v : Fin k → ZMod 11) (hDistinct : Function.Injective v) (d : Fin k) :
    C22LocalDividedBinomialColumn q v d :=
  Classical.choice (c22Local_dividedBinomialColumn_nonempty q v hDistinct d)

/-- Canonical map from the cyclotomic integers into their localization. -/
abbrev c22MatchedCyclotomic11ToLocalRing (q : C22ProjectiveRoot) :
    C22MatchedCyclotomic11Integers →+* C22MatchedCyclotomic11AtResiduePrime q :=
  algebraMap C22MatchedCyclotomic11Integers (C22MatchedCyclotomic11AtResiduePrime q)

/-- Cyclotomic generator viewed in the local coefficient ring. -/
@[expose] def c22LocalBinomialGenerator (q : C22ProjectiveRoot) :
    C22MatchedCyclotomic11AtResiduePrime q :=
  c22MatchedCyclotomic11ToLocalRing q (c22MatchedCyclotomic11IntegralGenerator q)

/-- Difference of the local generator and one. -/
def c22LocalBinomialRootSubOne (q : C22ProjectiveRoot) : C22MatchedCyclotomic11AtResiduePrime q :=
  c22LocalBinomialGenerator q - 1

/-- Geometric sum transported to the local coefficient ring. -/
def c22LocalBinomialGeomFactor (q : C22ProjectiveRoot) (x : ZMod 11) :
    C22MatchedCyclotomic11AtResiduePrime q :=
  c22MatchedCyclotomic11ToLocalRing q (c22MatchedCyclotomic11GeomFactor q x.val)

private theorem c22LocalBinomialRootSubOne_geom (q : C22ProjectiveRoot) (x : ZMod 11) :
    1 + c22LocalBinomialRootSubOne q * c22LocalBinomialGeomFactor q x =
      c22LocalBinomialGenerator q ^ x.val := by
  have h : c22LocalBinomialRootSubOne q * c22LocalBinomialGeomFactor q x =
      c22LocalBinomialGenerator q ^ x.val - 1 := by
    simpa only [c22LocalBinomialRootSubOne, c22LocalBinomialGeomFactor, c22LocalBinomialGenerator,
      map_mul, map_sub, map_one, map_pow] using
      congrArg (c22MatchedCyclotomic11ToLocalRing q)
        (c22MatchedCyclotomic11_rootSubOne_mul_geomFactor q x.val)
  rw [h, add_comm, sub_add_cancel]

private theorem c22LocalBinomialWordPolynomial_eval_site (q : C22ProjectiveRoot)
    {k : ℕ} (v : Fin k → ZMod 11)
        (c : Fin k → C22MatchedCyclotomic11AtResiduePrime q) (x : ZMod 11) :
    (c22LocalBinomialWordPolynomial q v c).eval
        (c22LocalBinomialRootSubOne q * c22LocalBinomialGeomFactor q x) =
      ∑ i : Fin k, c i * c22LocalBinomialGenerator q ^ ((v i).val * x.val) := by
  unfold c22LocalBinomialWordPolynomial
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, c22LocalBinomialRootSubOne_geom,
    ← pow_mul, Nat.mul_comm x.val (v i).val]

/-- Value of the divided column with the geometric factor restored. -/
@[expose] def C22LocalDividedBinomialColumn.value {q : C22ProjectiveRoot}
    {k : ℕ} {v : Fin k → ZMod 11} {d : Fin k} (B : C22LocalDividedBinomialColumn q v d)
    (x : ZMod 11) : C22MatchedCyclotomic11AtResiduePrime q :=
  c22LocalBinomialGeomFactor q x ^ d.val *
    B.quotientPolynomial.eval (c22LocalBinomialRootSubOne q * c22LocalBinomialGeomFactor q x)

theorem C22LocalDividedBinomialColumn.word_eq_and_residue {q : C22ProjectiveRoot}
    {k : ℕ} {v : Fin k → ZMod 11} {d : Fin k} (B : C22LocalDividedBinomialColumn q v d)
    (x : ZMod 11) :
    (∑ i : Fin k, B.weights i * c22LocalBinomialGenerator q ^ ((v i).val * x.val)) =
        c22LocalBinomialRootSubOne q ^ d.val * B.value x ∧
      c22MatchedCyclotomic11LocalResidueMap q (B.value x) = x ^ d.val := by
  let π := c22LocalBinomialRootSubOne q
  let G := c22LocalBinomialGeomFactor q x
  let ρ := c22MatchedCyclotomic11LocalResidueMap q
  constructor
  · calc
      _ = (c22LocalBinomialWordPolynomial q v B.weights).eval (π * G) :=
        (c22LocalBinomialWordPolynomial_eval_site q v B.weights x).symm
      _ = (Polynomial.X ^ d.val * B.quotientPolynomial).eval (π * G) := by rw [B.factorization]
      _ = _ := by
        change (Polynomial.X ^ d.val * B.quotientPolynomial).eval (π * G) =
          π ^ d.val * (G ^ d.val * B.quotientPolynomial.eval (π * G))
        rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_pow, mul_assoc]
  · have hPi : ρ π = 0 := by
      simp only [ρ, π, c22LocalBinomialRootSubOne, c22LocalBinomialGenerator,
        c22MatchedCyclotomic11ToLocalRing, map_sub, map_one,
        c22MatchedCyclotomic11LocalResidueMap_algebraMap,
        c22MatchedCyclotomic11ResidueMap_generator, sub_self]
    have hSite : ρ (π * G) = 0 := by rw [map_mul, hPi, zero_mul]
    have hG : ρ G = x := by
      simp only [ρ, G, c22LocalBinomialGeomFactor, c22MatchedCyclotomic11ToLocalRing,
        c22MatchedCyclotomic11LocalResidueMap_algebraMap,
        c22MatchedCyclotomic11Residue_geomFactor, ZMod.natCast_zmod_val]
    have hEval : ρ (B.quotientPolynomial.eval (π * G)) = 1 := by
      calc
        _ = B.quotientPolynomial.eval₂ ρ (ρ (π * G)) :=
          (Polynomial.eval₂_at_apply (p := B.quotientPolynomial) ρ (π * G)).symm
        _ = B.quotientPolynomial.eval₂ ρ 0 := by rw [hSite]
        _ = ρ (B.quotientPolynomial.coeff 0) :=
          Polynomial.eval₂_at_zero (p := B.quotientPolynomial) ρ
        _ = _ := by rw [B.quotient_coeff_zero, map_one]
    change ρ (G ^ d.val * B.quotientPolynomial.eval (π * G)) = x ^ d.val
    rw [map_mul, map_pow, hG, hEval, mul_one]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
