module

public import PSDirectionTest
import PSApproxBias
import PSApproxDegree
import PSApproxFourier
import PSApproxSlope
import PSApproxSplit
import PSApproxStep
import PSBadDirections
import PSCodeMoments
import PSCodePivots
import PSCodeScale
import PSCodeShadow
import PSCompletionTail
import PSCubicBit
import PSCubicRate
import PSCubicSaturation
import PSCutCoordinates
import PSCutEstimate
import PSCutPartition
import PSCutTransport
import PSDifferenceProofs
import PSDirectionBlock
import PSDirectionList
import PSDirectionRestriction
import PSDirectionTail
import PSExactStrong
import PSGridArithmetic
import PSGridCount
import PSGridFlat
import PSGridGreedy
import PSGridInterpolate
import PSGridOutput
import PSGridProjection
import PSGridPropagation
import PSGridRecords
import PSGridRate
import PSGridReduction
import PSGridSample
import PSGridSelect
import PSGridSelection
import PSGridSize
import PSGridWidth
import PSRateNumerics
import PSResults
import PSSignProofs
import PSStrongWindow
import PSTestTransfer
import PSWeakBudget
import PSWeakCombination
import PSWeakCutSuffix
import PSWeakGraft
import PSWeakInterpolation
import PSWeakRecords
import PSWeakResidual
import PSWeakSampling
import PSWeakSection
import PSWeakSections
import PSWeakWindow

/-! Weighted extraction on sums. Approximation by read-once linear branching programs. -/

public section
namespace PolynomialSums

/-- Theorem 1.1. Weighted extraction at every eligible interpolation degree. -/
theorem grid_extraction : GridExtraction :=
  grid_extraction_of_tests (grid_arithmetic grid_width grid_size_cost)
    (grid_reduction (grid_propagation grid_selection)
      (grid_sample grid_projection (grid_select grid_greedy) grid_interpolate))
    grid_flat_transfer (grid_count sign_tail grid_record_bound)

/-- Theorem 1.1. Parity and joint distance for several outputs. -/
theorem grid_output : GridOutput :=
  grid_output_of_extraction grid_extraction

/-- Section 1. Optimize the two rank bounds and pad factors for every smaller rank. -/
theorem grid_rate : GridRate :=
  grid_rate_of_extraction grid_extraction

/-- Section 5. Explicit output length, joint error and failure exponent for cubics. -/
theorem cubic_rate : CubicRate :=
  cubic_rate_of_extraction cubic_extraction

/-- Section 5. One cubic gives simultaneous weighted, rectangle and one-sided sign tests. -/
theorem cubic_bit_rate : CubicBitRate :=
  cubic_bit_of_rate robust_mono cubic_rate

/-- Section 5. At twice the entropy a rank correction and two signs attain bias one. -/
theorem cubic_saturation : CubicSaturation :=
  cubic_saturation_of_ceiling cubic_ceiling

/-- Section 6. The splitting tail bounds the probability of small exact strong programs. -/
theorem exact_strong_tail : ExactStrongTail :=
  exact_strong_of_rectangle rectangle_tail strong_program_lower

/-- Lemma 7.2. Cut at labelled edges using the pure rank of the past or strict past. -/
theorem test_transfer : TestTransfer :=
  test_transfer_of_cut (cut_partition weak_cut_suffix)
    (cut_part_bound cut_coordinates cut_transport)

/-- Section 7. At every positive degree, the tail holds for the best lower completion. -/
theorem completion_bound : CompletionBound :=
  completion_tail (direction_list_tail (direction_restriction eval_shift_drop)) direction_block

/-- Section 7. Fix the space and shifts independent modulo it before sampling. -/
theorem independent_bad_tail : IndependentBadTail :=
  independent_bad_of_lists completion_bound
    (direction_list_tail (direction_restriction eval_shift_drop))

/-- Section 7. Some subset of the rows has large quadratic rank per independent row. -/
theorem quadratic_rows : QuadraticRows :=
  code_growth_of_moments code_moments code_pivots code_shadow

/-- Section 7. The mean exceptional mass is small after adding a uniform linear form. -/
theorem affine_mask_cost : SmallMaskCost :=
  small_mask_cost weak_prefix_graft (mask_degree_drop eval_shift_drop)
    (mask_cost_step weak_prefix_graft)

/-- Lemma 7.3. Bound the probability that the exceptional subspace estimate fails. -/
theorem direction_tail : DirectionTail :=
  direction_tail_of_lists (direction_list_tail (direction_restriction eval_shift_drop))
    completion_bound

/-- Lemma 7.4. Many exceptional rows would give a signed rectangle of high evaluation rank. -/
theorem weak_sections : WeakSections :=
  weak_sections_of_records quadratic_rows
    (fun d hd => evaluation_rank d (by omega)) weak_sampling
    (fun d => weak_record_tail d (weak_fixed_tail d sign_tail (weak_interpolation d)))

/-- Theorem 7.1. Size-dependent correlation bound under every lower-degree change. -/
theorem strong_correlation : StrongCorrelation :=
  strong_correlation_of_test test_transfer direction_tail direction_test

/-- Theorem 7.1. Correlation against weakly read-once programs with auxiliary bits. -/
theorem weak_program_lower : WeakProgramLower :=
  weak_program_lower_of_test test_transfer weak_sections

/-- Theorem 7.1. A weakly read-once approximator for each polynomial. -/
theorem weak_program_upper : WeakProgramUpper :=
  weak_program_upper_of_builds
    (weak_approximation
      affine_mask_cost
      (mask_fourier eval_shift_drop) mask_splitting (correlation_approximation eval_shift_drop))
    (weak_combination_build weak_residual_split)
    (weak_section_build weak_prefix_graft weak_residual_split)

/-- Section 7. At fixed error the typical strong saving is of order n^(1/(D−1)). -/
theorem strong_window : StrongWindow :=
  strong_window_of_bounds strong_correlation coordinate_program_upper coordinate_is_strong
    small_budget

/-- Section 7. At fixed error and D ≥ 4 the typical weak saving is of order n^(1/(D−2)). -/
theorem weak_window : WeakWindow :=
  weak_window_of_bounds weak_program_lower weak_program_upper small_budget

end PolynomialSums
