module

public import WalshRank

import WBoost
import WCorrelation
import WGAffine
import WGCircuit
import WGEvaluate
import WGHash
import WGIsolation
import WGLeaves
import WGLevels
import WGOne
import WGWeights
import WGeoBounds
import WGeoCompare
import WGeoFinal
import WGeoMain
import WInterpretation
import WLaw
import WMultiProduct
import WMultiTest
import WRGap
import WSelect
import WSign
import WTolerance

/-! # The statements selected for comparison -/

public section
namespace WalshRank.Verified

/-- Section 1. Measurable errors permit a finite law. -/
theorem law : FiniteLaw := WalshRank.finite_law

/-- Theorem 1.1. Correlation with inner product. -/
theorem correlation : Correlation := WalshRank.Bridge.correlation

/-- Section 1. Accuracy and correlation. -/
theorem agreement : Agreement := WalshRank.agreement_fraction

/-- Section 1. Polynomial rank. -/
theorem advantage : PolynomialPrediction := WalshRank.Bridge.polynomial_prediction

/-- Section 1. Cosine of a sign matrix. -/
theorem sign : SignOverlap := WalshRank.sign_overlap

/-- Theorem 1.2. Cosine after arbitrary sparse edits. -/
theorem overlap : OverlapBound := WalshRank.Bridge.overlap

/-- Corollary 1.3. Rigidity with entrywise tolerance. -/
theorem rigidity : Rigidity := WalshRank.Bridge.rigidity

/-- Section 1. A small rescaling changes every entry. -/
theorem nearby : Nearby := WalshRank.nearby_table

/-- Lemma 1.4. Pointwise error reduction. -/
theorem amplify : Amplify := WalshRank.amplify

/-- Section 1. Choose one prediction with few disagreements. -/
theorem fix : FixCoins := WalshRank.fix_coins

/-- Lemma 2.1. Copy labels and create one matching pair. -/
theorem copy : Bridge.Copy := WalshRank.Bridge.copy_labels

/-- Theorem 2.2. Bound the cosine using the matched rectangle. -/
theorem angle : Bridge.ChargedTest := WalshRank.Bridge.charged_test

/-- Section 2. Cost from the rank. -/
theorem rankcost : Bridge.RankCost := WalshRank.Bridge.rank_cost

/-- Section 2. Cost from the support. -/
theorem sparsecost : Bridge.SparseCost := WalshRank.Bridge.sparse_cost

/-- Theorem 2.3. Cosine bound inside the quarter circle. -/
theorem comparison : RectComparison := WalshRank.Bridge.comparison

/-- Section 2. Strict gap inside the circle. -/
theorem margin : PositiveMargin := WalshRank.positive_margin

/-- Lemma 3.1. No such expansion for all large r and every m ≥ r. -/
theorem grid : Bridge.GridBound := WalshRank.Bridge.grid_bound

/-- Section 3. A finite sample close to the mean. -/
theorem sampling : Bridge.SampleMean := WalshRank.Bridge.sample_mean

/-- Theorem 4.1. Predict the product with a single error budget. -/
theorem product : ProductRank := WalshRank.Product.product_rank

/-- Theorem 4.2. Weighted prediction using the two sums of labels. -/
theorem sums : SumTest := WalshRank.Product.sum_test

/-- Section 5. Conjunction via negation. -/
theorem conjunction : Gates.AndClosure := WalshRank.Gates.and_closure

/-- Theorem 5.1. Weighted sign and bit outputs. -/
theorem circuits : Gates.CircuitBound := WalshRank.Bridge.circuits

/-- Corollary 5.2. One equality test. -/
theorem equality : Gates.EqualityLeaf := WalshRank.Gates.equality_leaf

/-- Corollary 5.2. One test per rectangle. -/
theorem rectangle : Gates.RectangleLeaf := WalshRank.Gates.rectangle_leaf

/-- Corollary 5.2. One test per affine subspace. -/
theorem affine : Gates.AffineLeaf := WalshRank.Gates.affine_leaf

/-- Corollary 5.2. Real comparisons use at most `n + 1` equality tests. -/
theorem order : Gates.ComparisonLeaf := WalshRank.Gates.comparison_leaf

/-- Section 5. Special cases of the circuit bound. -/
theorem rates : CircuitRates := WalshRank.Bridge.circuit_rates

/-- Section 5. Hashing a leaf. -/
theorem hash : Gates.HashLeaf := WalshRank.Gates.hash_leaf

/-- Section 5. Simulating a disjunction. -/
theorem gate : Gates.OneGate := WalshRank.Gates.gate_simulation

/-- Section 5. Probabilistic rank of the circuit. -/
theorem rank : Gates.RankBound := WalshRank.Gates.formula_rank

/-- Section 5. Real weights and bit outputs. -/
theorem weights : Gates.Weights := WalshRank.Gates.weights

/-- Section 5. Isolating one accepting child. -/
theorem isolation : Gates.Isolation := WalshRank.Gates.isolation

/-- Section 5. Rank and correctness of the polynomial. -/
theorem evaluate : Gates.EvaluateGate := WalshRank.Gates.evaluate_gate

end WalshRank.Verified
