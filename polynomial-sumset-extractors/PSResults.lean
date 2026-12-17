module

public import PSCost
import ADResults
import PSActiveSupport
import PSAdaptiveProofs
import PSBiasReveal
import PSConcentrate
import PSCubicProofs
import PSCubicProofsFeatures
import PSCuts
import PSEvalProofs
import PSExtractionProofs
import PSFlatGeometry
import PSFlatProbability
import PSFourier
import PSGeometryProofs
import PSGradient
import PSGradientLower
import PSGraph
import PSGroup
import PSGrowth
import PSHash
import PSHashRank
import PSInitial
import PSLocalization
import PSMoment
import PSParityProofs
import PSPolarRank
import PSPrefix
import PSProgramsProofs
import PSProgramsProofsCoordinate
import PSProjection
import PSRandomProofs
import PSRankProofs
import PSRectangle
import PSResidual
import PSRowsProofs
import PSScale
import PSSelectProofs
import PSSeventh
import PSSeventhCollision
import PSSeventhHalf
import PSSeventhOutput
import PSShift
import PSSpanGeometry
import PSSuffixTests
import PSTransfer
import PSUpperProofs

/-! Results on ranks, gradients, sumsets, cubics and programs in dependency order. -/

public section
namespace PolynomialSums

/-- Lemma 3.1. Evaluation rank at arbitrary positive degree. -/
theorem evaluation_rank : Statement.evaluationRank := fun j hj =>
  evaluation_rank_of_cuts j hj (evaluation_cuts linear_hash)

/-- Lemma 3.1. Spread retains a factor of the ambient dimension. -/
theorem spread_rank : Statement.spreadRank := fun d hd =>
  spread_rank_of_cuts d hd (evaluation_cuts linear_hash)

/-- Lemma 3.2. One choice of blocks works on every large subset of the retained set. -/
theorem block_rank : Statement.blockRank := fun d hd =>
  block_rank_of_sampling d hd (group_sampling d hd) (block_cuts linear_hash)

/-- Lemma 3.3. Many lists admit a choice of initial rows. -/
theorem selection : Statement.selection := fun d hd =>
  selection_of_long d hd (long_selection_of_ranks d hd (spread_rank d hd) (block_rank d hd))

/-- Lemma 4.1. The relations count the kernel of the transposed evaluation map. -/
theorem moment_bound : Statement.momentBound := fun d _hd =>
  moment_of_gradient d grad_eq_sum_tangent

/-- Lemma 4.2. Count the possible initial directions and then the extensions. -/
theorem relation_count : Statement.relationCount := fun d hd =>
  row_growth d hd (initial_pair_bound d hd (direction_bound d hd)) (one_row_bound d hd)

/-- Lemma 4.3. Hits in a small linear space expose many independent differences. -/
theorem concentration_tail : Statement.concentrationTail := fun d hd =>
  concentration_of_rank d hd (evaluation_rank d (by omega))

/-- Theorem 2.1. Uniform bound for any fixed gradient prescription. -/
theorem gradient_tail : Statement.gradientTail := fun d hd =>
  gradient_tail_of_estimates d hd (concentration_tail d hd) (selection d hd)
    (relation_count d hd) (moment_bound d hd)

/-- Theorem 2.1. Matching probability lower bound for a zero prescription. -/
theorem gradient_lower : GradientLower :=
  gradient_lower_of_flat flat_geometry (zero_on_flat_bound active_support)

/-- Corollary 2.2. The exponent grows with the rank of the input projection. -/
theorem projected_tail : ProjectedTail :=
  projected_tail_of_transfer (fun d hd => rank_transfer d hd exists_eval_comp_affine) gradient_tail

/-- Corollary 2.2. A coordinate section gives the matching lower bound. -/
theorem projected_lower : ProjectedLower :=
  projected_lower_of_flat flat_geometry (zero_on_flat_bound active_support)

/-- Corollary 2.2. An unrestricted flat with enough hits has projection rank at least k. -/
theorem section_tail : Statement.sectionTail := fun d hd =>
  section_of_transfer d (gradient_transfer d hd exists_eval_comp_affine) (gradient_tail d hd)

/-- Theorem 1.2. Upper bound on splitting for a fixed mask and minimum sumset dimension. -/
theorem span_tail : SpanTail :=
  span_tail_of_transfer (fun d hd => rank_transfer d hd exists_eval_comp_affine) gradient_tail

/-- Theorem 1.2. A flat and its translates realize the monochromatic lower bound. -/
theorem span_lower : SpanLower :=
  span_lower_of_flat flat_geometry (zero_on_flat_bound active_support)

/-- Theorem 1.2. Probability of a splitting on any large rectangle for one fixed mask. -/
theorem rectangle_tail : Statement.rectangleTail := fun d hd =>
  rectangle_of_span span_tail d hd

/-- Theorem 1.2. A fixed coordinate flat gives the matching lower bound. -/
theorem flat_witness : Statement.flatWitness := fun d hd =>
  flat_witness_of_span span_lower d hd

/-- Theorem 1.2. Given a monochromatic example, all examples typically have small dimension. -/
theorem localization : Localization :=
  localization_of_bounds span_tail flat_witness

/-- Corollary 1.3. Upper bound on the probability that any nonzero parity splits. -/
theorem span_parity_tail : SpanParityTail :=
  span_parity_of_tail span_tail

/-- Corollary 1.3. Only the active coefficients of degree at least three can obstruct splitting. -/
theorem span_parity_ceiling : SpanParityCeiling :=
  span_ceiling_of_support flat_geometry active_support

/-- Corollary 1.3. The parity bound without a dimension restriction. -/
theorem parity_tail : Statement.parityTail := fun d hd =>
  parity_of_span span_parity_tail d hd

/-- Corollary 1.3. Necessary output length bound at level k without a mask. -/
theorem parity_ceiling : Statement.parityCeiling := fun d hd =>
  ceiling_of_span span_parity_ceiling d hd

/-- Theorem 5.1. Appending the rank factors enlarges both cubic feature maps to
dimension `2n + 2h` for weighted approximate duality. -/
theorem cubic_bias : CubicBias :=
  cubic_bias_of_duality ApproximateDuality.duality_holds

/-- Theorem 5.1. After affine substitution in `k` bits, the cubic sum table has rank
at most `2k` after removing a row function and a column function. -/
theorem cubic_ceiling : CubicCeiling :=
  cubic_ceiling_of_features exists_eval_comp_affine

/-- Corollary 5.2. The conditional Fourier bound allows either input to be revealed. -/
theorem strong_cubic_output : StrongCubicOutput :=
  strong_of_bias cubic_bias eval_sum_smul

/-- Corollary 5.3. Simultaneous extraction for a random tuple of cubics. -/
theorem cubic_extraction : CubicExtraction :=
  extraction_of_cubic (parity_tail 2 le_rfl) cubic_bias strong_cubic_output

/-- Theorem 6.1. A coordinate program with no repeated query is strongly read-once. -/
theorem coordinate_is_strong : CoordinateIsStrong := by
  rintro n s P ⟨i, hi, edges⟩
  exact strong_of_coordinate_edges P i hi edges

/-- Theorem 6.1. Size of a strongly read-once program for a table with no splitting. -/
theorem strong_program_lower : StrongProgramLower :=
  strong_program_lower_of_partition large_part_decomposition

/-- Theorem 6.1. Agreement under the one-sided sign test. -/
theorem strong_program_agreement : StrongProgramAgreement :=
  strong_program_agreement_of_partition large_part_decomposition

/-- Theorem 6.2. A fixed order suffices for the upper bound. -/
theorem coordinate_program_upper : CoordinateProgramUpper :=
  coordinate_upper_of_residuals coordinate_program_of_residuals

/-- Theorem 6.2. For a typical polynomial, adaptivity saves at most a constant in log size. -/
theorem coordinate_program_lower : CoordinateProgramLower :=
  coordinate_lower_of_restrictions
    (typical_adaptive_restrictions suffix_coefficient_tests shift_coefficient_count
      polar_rank_tail adaptive_restriction_scale)
    adaptive_prefix_count

/-- Theorem 5.4. Seventh powers on large rectangles and under low-rank changes. -/
theorem seventh_power : SeventhPower :=
  seventh_of_duality ApproximateDuality.duality_holds

/-- Proposition 5.5. The sharp dimension boundary for the seventh power. -/
theorem seventh_boundary : SeventhBoundary :=
  seventh_boundary_of_ceiling cubic_ceiling

/-- Corollary 5.6. Joint extraction from a surjective binary linear image of the seventh power. -/
theorem seventh_output : SeventhOutput :=
  seventh_output_of_power seventh_power eval_sum_smul

/-- Theorem 5.7. A collision bound gives joint error below 1/10 when each min-entropy is
at least k, 2k ≥ n + 24 and the additional correction has rank at most k. -/
theorem seventh_collision : SeventhCollision :=
  seventh_collision_of_reveal bias_revealed

/-- Proposition 5.8. Vanishing on a half-dimensional subspace. -/
theorem seventh_half : SeventhHalf := by
  intro m hm K _ _ e T _
  exact Seventh.half_dimension m hm K e T

end PolynomialSums
