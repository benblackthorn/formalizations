# Provenance of vendored Reverse Minkowski formalization

The original source is distributed under the Apache License, Version 2.0.
See the [supplement’s licence text](../../LICENSE) and the upstream [NOTICE](NOTICE).

- The proof in `Submission.lean` and `Submission/` comes from
  [leaneval-deepseek](https://github.com/SkidanovAlex/leaneval-deepseek/tree/896822d055dbaee35de1ca04cf46c2bf203000c9/annals_reverse_minkowski).
  The upstream proof has 334 Lean files under `Submission.lean` and `Submission/`.
  This copy keeps 300 of those files, including the renamed module listed below.
  The path `Submission/Commons/Analysis/Fourier/gaussian_shift_psf_matrix_le_correct.lean`
  and the retained paths under `Submission/Fix/` come from the upstream pin.
- `ChallengeDeps.lean` comes from
  [lean-eval](https://github.com/leanprover/lean-eval/blob/dd42cf4ae36899031a9c40768adac775734d11ed/generated/annals_reverse_minkowski/ChallengeDeps.lean).

The vendored sources use the module system and the matching Mathlib 4.36.0
release. The port updates API names and proof steps for that release.
The generic symmetric-part integral estimate includes the measurable
singleton condition used by the current pushforward lemma. Its use for
Euclidean space supplies this instance. The Lake targets are
`ChallengeDeps` and `Submission`.

The vendored Lake targets treat Lean warnings as errors. The retained
Lean sources qualify ambiguous names, remove redundant proof steps,
and make existing section instance parameters explicit where the
compiler needs them in a declaration's binders. `Submission/ShapeDeriv.lean`
and `Submission/Commons/Lattice/Gaussian/orthFam_mass_prod.lean` omit the
upstream `set_option maxHeartbeats 0` directives and compile within Lean's
default heartbeat limit. Modified files carry change notices.

## Documentation changes in retained Lean files

Oded Regev and Noah Stephens-Davidowitz published Theorem 1.2 in
[A reverse Minkowski theorem](https://annals.math.princeton.edu/2024/199-1/p01).
Katerina Hristova formalized its statement in
[AnnalsChallenge](https://github.com/ImperialCollegeLondon/AnnalsChallenge/blob/e32eb14/AnnalsChallenge/AnnalsOfMathematics/2024-199-1-ReverseMinkowski.lean).
LeanEval credits Hristova as the submitter and carries the statement in
`Challenge.lean` and its definitions in `ChallengeDeps.lean`. The LeanEval
statement spells the sublattice inclusion binder `_hℒℒ'` in place of `hℒℒ'`.
The pin above identifies the proof source. [NOTICE](NOTICE) gives its
copyright notice and LeanEval's notice.
[LeanEval source and credit](https://github.com/leanprover/lean-eval/blob/dd42cf4ae36899031a9c40768adac775734d11ed/generated/annals_reverse_minkowski/README.md).

Paths below are relative to this directory.

### Brascamp–Lieb, Ehrhard and Mehler

| File | Documentation changes |
| --- | --- |
| `Submission/BConjDiagonal.lean` | `even_poincare_smooth_of_range_density_all` puts strong log-concavity on the density and smoothness and evenness on the potential. |
| `Submission/Commons/Analysis/GaussianMeasure/brascamp_lieb_truncated.lean` | `dY` applies the total Fréchet derivative of `F` to `(0,1)`, with zero at points of nondifferentiability. `d2Y` applies the same operation to `dY F`. Their comments give differentiability and local `C²` conditions, respectively, for agreement with the ordinary slice derivatives. `crossFn` pairs `hessInv` of the slice gradient of `H` with the slice gradient of `dY F`. It gives zero for a singular slice Hessian and allows the swap under `crossFn_eq_swapped`. `schurPhi` is `dY H p - crossFn F H p`. `penLaplace_pos` and `penF_eq` require positive width and a measurable set of positive volume. `hessInv_energy_eq` requires a `C²` potential. `hessian_penF` requires positive width and a measurable convex set of positive volume. The product-step heading introduces the polarization and integrability estimates. The comment at the `wVar_quad` call in `bl_slice_quad` identifies the weighted variance expansion. |
| `Submission/Commons/Analysis/GaussianMeasure/ehrhard_functional_1d.lean` | “Borell’s heat-flow argument” gives the conditions for the diagonal second derivative at a spatial minimum to equal `4π` times the time derivative. It requires admissible `f` and `g`, `abs h ≤ 1`, `t > 0`, and `0 < lam < 1`. `SliceD` and `BW` give their derivative interpretations for positive time and admissible `f` and `g`. `SliceD` also requires `abs h ≤ 1`. `moreau` applies the Gaussian CDF to a supremum over `ψ y > 0`, using `gphi (ψ y) - abs (x - y) / s` inside the supremum. It identifies `gphi` as the Gaussian quantile on `(0,1)`. The module header names the one-dimensional functional inequality, its Gaussian density and the proof's treatment of interior and endpoint weights. `hp_moreau` gives the positive width, interior mixing weight, nonempty positive sets and bound `hb x ≤ 1 - η` for `η > 0`. |
| `Submission/Cvp.lean` | `psiCan_eq_psi` states agreement on the open Voronoi cell of `y`. `F_le_psiCan` requires `F` to be nonincreasing in the norm across all directions. |
| `Submission/KConvex.lean` | “The Mehler (Ornstein–Uhlenbeck) operator” and `mehler_hermSum` give the condition `abs ρ < 1` for multiplication of Hermite coefficients by `ρ` to their degree. The section and `mehler_gauge_le_normalized` state Jensen's upper bound by the average of the gauge. The docstring names convexity, absorbency, balance and integrability of both integrands. |
| `Submission/StableOpen.lean` | `finSet` specifies rank `r`, `r` generators and a Gram determinant at most `4`. `finSet_finite` gives finiteness for discrete `L` with `IsZLattice ℝ L`. |
| `Submission/Transport.lean` | `pullback` takes the integer span of the images of a basis of the discrete submodule `N` under `toSpanMap`. Containment in `ℒ` follows under `N ≤ transLattice ℒ` by `pullback_le_lattice`. |

### Filtration, quotient and shape estimates

| File | Documentation changes |
| --- | --- |
| `Submission/Commons/Analysis/Convex/brascamp_lieb_one_dim_sharp.lean` | `cutoffB` equals one for `abs x ≤ 1` and zero for `abs x ≥ 2`, including both endpoints. |
| `Submission/Commons/Analysis/Fourier/gaussian_psf_core.lean` | `cgauss_bound` states the coercivity hypotheses `0 < a` and `∀ v, sqNormId v ≤ a * sqNormMat C v` and specifies one summable sequence bounding `‖cgauss C (x + intToReal k)‖` for every lattice shift `k` and every `x` in the open box of radius `1/2` about `x₀`. `mFourierLift` pulls back `UnitAddTorus.mFourier (-m)` along the quotient map from `d → ℝ` to the torus. The proof comment in `gaussian_psf_core` spells out the matrix `(C⁻¹).transpose` in the second factor. |
| `Submission/Commons/Lattice/PoissonSummation/lattice_psf.lean` | `dualVec` takes row `j` of the given matrix `M`. It is dual to basis column `j` when `M` is the inverse of the basis matrix. |
| `Submission/Filtration.lean` | “Canonical lattice filtration and Gaussian mass” allows intermediate minima on the lower hull segment. `det_smulLattice` requires a discrete lattice and a nonzero scale. `det_intermediate_mul` specifies primitivity, the orthogonal projection, and discreteness of the primitive sublattice, projected sublattice and pullback. `quotScale` subtracts the two integer ranks in `ℝ` for the denominator. For a primitive sublattice of a discrete lattice and a positive rank difference, this is the quotient rank. `stable_quot_of_extremal` states the discreteness, primitivity and strict rank conditions for stability after scaling by `quotScale`. `vtx_rank_le`, `vtxMinimizer`, and its discreteness, inclusion and rank lemmas apply at any selected rank. `vtxMinimizer_bot` requires the first selected rank to be zero. `vtxChain` selects the rank at index `min i k` and gives a nested sequence under the hull hypotheses. The proof of `vtxChain_extremal` names the rewritten endpoint inclusions. |
| `Submission/FundBody.lean` | The module header drops the reference to the omitted `CellTransport.voronoi_cylinder` and summarizes the orthogonal-sum Voronoi cell intersection, the Gaussian mass factorization, the subspace-interior sum and the quotient projection. `voronoi_sup_inter` states the two directions of the orthogonal-sum Voronoi cell equality. “The γ-split (orthogonal product of Gaussian masses)” specifies finite dimension for `phiOf_eq_orthogonalDecomposition`. It gives the Borel condition for `phiOf_measurableEmbedding` and `phiOf_measurePreserving`. These facts support the mass factorization in `gammaMassGen_split`. `mem_scaled_image_iff` puts the scale on the point and on each of its components in the membership test. |
| `Submission/Isotropic.lean` | “Isotropy of the Voronoi cell from a constrained local minimum” and `normCurve_shapeG_hasDerivAt` locate the derivative at `t = 0`. `mvec_one_add_norm_le` gives the bound for every vector, with `K` the sum of the absolute matrix entries. `shapeG_deviation` names `det_mul_shapeH_sub_shapeG_le'` as the source of the quadratic bound. `gammaMass_one_image_eq_shapeG` identifies the image lattice's Voronoi cell and requires `abs (A.det) = 1`. |
| `Submission/QuotientLattice.lean` | “Orthogonal projection of an integer submodule” and `quotLattice` distinguish the general projection onto `Sᗮ` from the discrete quotient for a discrete lattice and primitive sublattice with span `S`. `summable_mass` specifies discreteness and positive scale. `realSpan_eq_span_basis` describes the integer basis as chosen. `discrete_quotLattice` requires a discrete host and a primitive sublattice. `mass_le_mul_quot` requires three discrete lattices and a common positive scale. It projects the host onto the orthogonal complement of the sublattice span. |
| `Submission/SameGrad.lean` | The module header specifies a discrete full-rank lattice, invertible `A`, the determinant-scaled difference bound and differentiation at the identity. `infDist_lattice_translate_eq` drops its step label and states lattice-translation invariance of distance. `span_top_map` specifies a discrete full-rank lattice and an invertible linear map. `cell_dist_integral_image_eq` states the identity between the distance integral on the image cell and the norm integral on the image lattice's own cell. It specifies full rank, discreteness and invertibility. `abs_sub_sq_le` requires differentiability on `[0,B²]`. `cell_integral_difference_eq` specifies integrability of both integrands on the image cell and states the difference of the two cell integrals. `det_mul_shapeH_sub_shapeG` drops its step label and requires invertible `A`. `det_mul_shapeH_sub_shapeG_le` and `det_mul_shapeH_sub_shapeG_le'` state the quadratic bound for the determinant-scaled difference. The latter comment explains integrability by measurability, boundedness and finite image-cell volume. |

### Gaussian and lattice estimates

| File | Documentation changes |
| --- | --- |
| `Submission/Boundary.lean` | `psiCan_measurable` describes the residual `x - y` inside the open cell at `y` and the identity outside the union of those cells. |
| `Submission/Commons/Analysis/GaussianMeasure/ball_mass_ge_cdf_sub.lean` | The comment above `gaussian_ball_tail_upper_poly_aux` identifies the polynomial as a prefactor of the Gaussian tail bound. |
| `Submission/Commons/Analysis/GaussianMeasure/bobkov_maximum_mass_of_B_conjecture.lean` | Removes the extra “Bobkov's maximum-mass property, assuming the diagonal (B)-conjecture” heading above `gammaMass_eq_setImage`, which rewrites Gaussian mass under scaling. |
| `Submission/Commons/Analysis/GaussianMeasure/ehrhard_inequality_one_convex.lean` | “Ehrhard’s inequality for Borel sets in ℝⁿ” describes the two Borel sets in `ehrhard_inequality_one_convex`. For `0 ≤ λ ≤ 1`, the lower bound uses the Gaussian mass of `(-∞, (1-λ)s + λt]`. The half-line masses at `s` and `t` bound the masses of the input sets from below. |
| `Submission/Commons/Analysis/GaussianMeasure/even_poincare_smooth_of_range_dense.lean` | `even_poincare_smooth_of_range_dense` specifies weighted `L²` approximation of the given `h` by weighted Laplacians of smooth, even, compactly supported functions. It also names the assumed energy bound for that operator. |
| `Submission/Commons/Analysis/GaussianMeasure/even_poincare_truncated_of_smooth.lean` | `even_poincare_truncated_of_smooth` requires positive Gaussian mass for the normalized restriction. It describes the whole-space assumption `H` for an even `C²`, `2π`-strongly convex potential and drops a reference to an absent declaration. |
| `Submission/Commons/Analysis/Sobolev/memSobolev_one_of_weak_solutionH1.lean` | `memSobolev_one_of_weak_solutionH1` specifies a `C²` drift potential `f` and states the test functions and the distributional density premise `hDensity`. |
| `Submission/Commons/Geometry/Convex/John/john_ellipsoid.lean` | `rankOne` has rank one for `u ≠ 0` and is zero for `u = 0`. |
| `Submission/Commons/Geometry/Convex/John/john_sandwich_symmetric.lean` | `john_le_of_contact` specifies compactness of the convex set and inclusion of the closed unit ball. |
| `Submission/Commons/Geometry/LowerHull/vertex_below_chord.lean` | The left and right supporting-line comments for `vbc_hull_left_claim` and `vbc_hull_right_claim` name vertices `M - 1, M` and `M, M + 1`, respectively. The proof comment in `vbc_hull_right_claim` describes membership in segment `s` by comparing abscissas at vertex `s + 1`. |
| `Submission/Commons/GeometryOfNumbers/EllNorm/lewis_ellNorm_max.lean` | `hasDerivAt_det_add_smul` requires an invertible matrix for Jacobi's formula at zero. `trace_le_of_isMaxOn_det` gives the trace bound for a determinant maximizer with positive determinant. `ellSq_coercivity` gives a constant `c > 0` independent of `B` with `c * ∑ i j, (B i j) ^ 2 ≤ ellSqGauss K B`. It and `ellSqGauss_convex_aux` require compact convex `K` with zero in the interior. `continuous_ellSqGauss` requires convexity and zero in the interior. `ellSqGauss_smul` gives degree-two scaling for nonnegative scalars. |
| `Submission/Commons/Lattice/Counting/finite_sublattices_int_count.lean` | `real_prod_ge_factor_abs` concerns a finite family of real numbers with every absolute value at least one. The product of those absolute values bounds each factor. |
| `Submission/Commons/Lattice/Counting/lattice_count_int.lean` | The proof comment in `lattice_count_int` compares reciprocals of successive minima and then multiplies by `2 * R`. |
| `Submission/Commons/Lattice/Minkowski/bounded_basis_of_bounded_realizers.lean` | `repr_prefix_zero` and `coord_zero_outside` include index `t` in the vanishing range `j ≥ t`. `realizer_notin_prefix` identifies the realizer at zero-based index `t`. |
| `Submission/Commons/Lattice/Minkowski/flag_basis.lean` | `finrank_int_Q` and `Q_basis` specify real linear independence of `v`. `chain_step` asserts existence of a basis at the next rank with the flag property. The proof extends the given basis. |
| `Submission/Commons/Measure/Analytic/analyticSet_exists_measurable_hull.lean` | `range_eq_suslin_closure` requires a Hausdorff target for the continuous image of Baire space to equal the Suslin operation on the closures of the cylinder images. |
| `Submission/EllEllStar.lean` | The module header and `EllEllStarHyp` specify compactness and symmetry about the origin. `toLpLin_matrixOf_eq` states the column-matrix action on `x` directly. `integral_sSup_inner_eq` states that the integral of the squared support function of `B '' K` against `exp(-π‖x‖²)` equals `ellSq (polar K) Bᵀ / (gaussZ m * (2 * Real.pi))`. `EllEllStarHyp` names Lewis's determinant maximizer, John's Euclidean comparison and K-convexity as proof inputs. |
| `Submission/EpsVoronoi.lean` | `mem_vadd_ball` and `image_cell_subset_scale` use closed balls. `image_cell_subset_scale` states the positive inner radius, nonnegative displacement bound and scale factor. |
| `Submission/Fix/HermiteProductDenseL2.lean` | `ae_zero_of_forall_mvpoly_integral_eq_zero` identifies the measures with equal characteristic functions by their densities, the positive and negative parts of `φ` relative to the Gaussian measure. It drops a reference to an absent Hermite declaration. |
| `Submission/IsotropicMass.lean` | “Scale monotonicity and Bobkov's maximum-mass property” introduces the two results. `gammaMass_mono_param` requires `0 < s ≤ s'`. `bobkov_maximum_mass` specifies positive scale and cites Proposition 4.3 of Regev and Stephens-Davidowitz. `isotropic_mass` cites their Theorem 4.2, identifies the volume-one case, and points to `Submission.MainStable.interior_minimizer_gamma_of_stable` for the Voronoi application. |
| `Submission/Poisson.lean` | `rho_gamma_psf` states Poisson summation for a full-rank lattice at positive scale and omits an ambiguous equation locator. |
| `Submission/ShapeDeriv.lean` | “Shape derivative along the affine position curve” locates the integrability premise at `t = 0` and the derivative domination in a neighborhood of zero. `Fd` describes the integrand, and the added docstring for `Fd'` describes its derivative in the path parameter. `mvec_one_add_lipschitz` bounds the displacement by the norm of the vector times the sum of the absolute matrix entries. |
| `Submission/StableClosure.lean` | Removes the detached comment before `cols_mem` about deriving a premise from stability via `norm_ge_one_of_stable`. |
| `Submission/Uncrossing.lean` | `det_sup_le_mul_of_primitive` specifies discreteness of `M₁`, `M₂` and their sum, in addition to the trivial intersection and primitivity in the sum. |
| `Submission/VoronoiMeasure.lean` | `finiteCellSum_le_integral` requires a nonnegative integrable function. `rho_le_three_halves_of_gamma_ge` specifies full rank and positive scale `s`. Its `2/3` lower bound is on the integral of `exp(-π‖x‖²)` over `s⁻¹ • V(ℒ)`. |

### Lattice projection, stability and auxiliary estimates

| File | Documentation changes |
| --- | --- |
| `Submission/Commons/Analysis/Asymptotics/growth_fderiv2_logLaplace.lean` | `integrable_exp_inner_gauss` states integrability on the ambient Euclidean space for `ε > 0`. |
| `Submission/Commons/Analysis/Gaussian/gaussian_kernel_partial_bounds.lean` | “An integrable Gaussian majorant for first and second partial derivatives of a scaled kernel” states the common majorant and the derivative orders in `gaussian_kernel_partial_bounds`. |
| `Submission/Commons/Analysis/GaussianMeasure/ou_hermite_eigenfunction.lean` | `gauss_shift_scale_integral` describes the Gaussian of mean `a` and standard deviation `s > 0`. “Unnormalized Gaussian integrals of Hermite polynomials” identifies the integrals used in `D`. |
| `Submission/Commons/Analysis/GaussianMeasure/second_moment_diagonal.lean` | “The second moment of the Gaussian `exp (-π‖x‖²)` in one coordinate” gives total mass one and centered coordinate variance `1/(2π)`. `second_moment_diagonal` states its moment for that density. |
| `Submission/Commons/Analysis/LogClaim/exp_neg_two_log_sq_add_lt_one.lean` | `exp_ge_sum_sub_rem` specifies a degree-nine Taylor polynomial and an order-ten error bound for `abs x ≤ 1`. |
| `Submission/Commons/Lattice/Counting/finite_sublattices_gram_le.lean` | `evalZ` evaluates integer basis coordinates in `Eu n`. `inL` uses a value in `Eu n` and a proof of membership in `L`. |
| `Submission/Commons/Lattice/Discrete/discreteTopology_quotLattice.lean` | The comments on `hyE` and `hbN_rel` in `discreteTopology_quotLattice` specify the coercions from `L0` through `ℒ` into `Coordinates n`. |
| `Submission/Commons/Lattice/Minkowski/minkowski_second_upper.lean` | “A successive-minima upper bound from lattice-point counting” identifies the counting argument. `tendsto_prodQ` requires positive minima and puts the divisor `N` inside each factor of the product. |
| `Submission/Commons/Lattice/Module/basis_extension_pure.lean` | `shiftFin` describes the function that adds `n0` to the index. `shiftFin_injective` states injectivity separately. |
| `Submission/Commons/Lattice/PoissonSummation/lattice_shifted_mass_le_rank.lean` | Local notation describes the real span, its coordinate space and the inclusion into the ambient space. The unused standalone definitions for the ambient space, span and coordinate space are absent. |
| `Submission/Commons/MeasureTheory/Real/exists_ucs_approx.lean` | `tendsto_toReal_of_le_ofReal` states the sequence comparison for `x n ≤ ENNReal.ofReal (r n)`, with `r` nonnegative and tending to zero. It concludes that `(x n).toReal` tends to zero. |
| `Submission/Disjointness.lean` | “Translate disjointness of the product Voronoi cell” names the discreteness of `Q` and the sum, orthogonality, and the spanning condition on `Q` in `voronoi_interior_disjoint`. `disjoint_image_transport` gives transfer from `D` to `C` along a surjective linear isometry that maps `C` onto `D`. |
| `Submission/LEllStar.lean` | `ellSq` integrates the squared gauge of `K` applied to `X x` against `μ m`. |
| `Submission/MainStable.lean` | `t` names the inverse Gaussian scale. `ball_half_scaled` states the preimage of the closed half-ball under scaling by `1/20` as the closed ball of radius ten. `boundary_factors_ge_two_thirds` names the boundary product bound directly. |
| `Submission/Prop72.lean` | The `gamma_stable` docstring gives the Voronoi Gaussian mass lower bound and locates the base cases and induction step. Its proof comment specifies strong induction on rank in the Euclidean coordinates of the sublattice and quotient. `RM_stable` gives the Gaussian lattice sum upper bound and identifies Poisson summation as the link. |
| `Submission/StableBoundary.lean` | “Gaussian mass at a stable boundary lattice” identifies the boundary relative to the space of determinant-one lattices. `boundary_gamma_of_primitive_det_one` specifies a stable full-rank host and a primitive determinant-one sublattice of rank in `[1,m)`. It identifies both the sublattice and its orthogonal quotient as stable. |
| `Submission/StableMinimizer.lean` | `exists_gamma_minimizing_seq` names the nonempty bounded-below set `gammaSet K hKd s` and gives the bound `sInf (gammaSet K hKd s) + 1/(n+1)` on the masses of the stable representatives in `K`. |

### Gaussian normalization, gauge bounds and low dimensions

| File | Documentation changes |
| --- | --- |
| `Submission/Commons/Analysis/Asymptotics/growth_fderiv_logLaplace.lean` | The proof comment in `growth_fderiv_logLaplace` puts the positive measure on the intersection of the centered ball with `A`. |
| `Submission/Commons/Analysis/Convex/exp_neg_integrable_of_convex_coercive.lean` | Two proof comments in `exp_neg_integrable_of_convex_coercive` identify the magnitudes of the chord slopes and where the chord lower bounds apply on the two tails. |
| `Submission/Commons/Analysis/GaussianMeasure/even_poincare_smooth_of_density_mean.lean` | `even_poincare_smooth_of_density_mean` describes the weighted `L²` approximation of even `C¹` targets of zero weighted mean with polynomial growth of their values and derivatives. The approximants are weighted Laplacians of smooth, compactly supported even functions. |
| `Submission/Commons/Analysis/GaussianMeasure/isFiniteMeasure_withDensity_exp_neg.lean` | `convexOn_le_fderiv` states the affine lower bound using the Fréchet derivative at zero. |
| `Submission/Commons/Analysis/GaussianMeasure/laplacian_weighted_comp_neg.lean` | `fderiv_neg_of_even` and `laplacian_weighted_comp_neg` specify total Fréchet derivatives. The commutation theorem assumes even `f` and puts the `C²` condition on `u`. |
| `Submission/Commons/Analysis/GaussianMeasure/memLp_weightedLaplacian_c2.lean` | `memLp_weightedLaplacian_c2` specifies a `C²` potential and a finite weighted measure. It drops the asserted polynomial growth premise on the derivative. |
| `Submission/Commons/Analysis/MeasureTheory/polar_integral_prod.lean` | `UnitSphere` is defined on a normed additive commutative group. |
| `Submission/Commons/Analysis/Sobolev/memSobolev_one_of_laplacian_memSobolev_neg_one.lean` | `fourierMultiplierCLM_add` requires temperate growth of both symbols for additivity. |
| `Submission/Commons/Analysis/SpecialFunctions/ball_volume_le.lean` | `ball_volume_le` connects the radius `r_m` to the lower bound on the dual ℓ-norm in Lemma 4.8 of Regev and Stephens-Davidowitz's arXiv version 6. The docstring gives the weak volume bound proved here. |
| `Submission/Commons/GeometryOfNumbers/EllNorm/integral_norm_sq_toLpLin_gaussian.lean` | “The Gaussian second moment of `‖B x‖`” identifies the Gaussian by its density `exp(-π‖x‖²)`. |
| `Submission/Commons/GeometryOfNumbers/brunn_minkowski_add.lean` | `exists_isCompact_subset_measureReal_lt` specifies a measurable set of finite positive volume for inner approximation. |
| `Submission/Commons/Lattice/Determinant/gram_det_independent.lean` | “Gram-determinant independence of the chosen Z-basis of a lattice” gives the real cast of each integer entry in the change-of-basis matrix. `gram_of_f_eq_transpose_mul` states `Gram_f = Cᵀ * Gram_e * C`. |
| `Submission/Commons/Lattice/Module/generators_basis_of_finrank.lean` | `generators_basis_of_finrank` states integer linear independence for `r` generators of a free integer submodule of rank `r`. |
| `Submission/Commons/Lattice/SuccessiveMinima/Basic.lean` | `successiveMinimum` takes an integer submodule and uses the infimum of nonnegative radii of closed balls centered at zero. |
| `Submission/Commons/LinearAlgebra/Matrix/gram_det_eq_of_span_eq.lean` | `det_gram_eq_of_mul_right` states the ordinary Gram determinant identity with factor `(det P)^2` for `U = V * P`. |
| `Submission/Commons/Measure/Integral/integrable_pow_mul_exp_neg_norm_sq.lean` | `one_add_pow_mul_exp_neg_mul_sq_le` specifies a positive Gaussian decay coefficient `c` and `t ≥ 0`. |
| `Submission/Fix/IntegrableGaussianMulGauge.lean` | “Gaussian integrability of a gauge” states the set conditions for the norm domination of the gauge. `integrable_gaussian_mul_gauge_of_norm_le` applies to a continuous function of polynomial growth and a shifted Gaussian weight with positive decay coefficient. |
| `Submission/Fix/IntegrableMehlerSq.lean` | “Square integrability of Mehler averages” gives the set hypotheses of `integrable_mehler_sq`, the condition `ρ² < 1`, and the weight `exp(-‖x‖²/2)`. |
| `Submission/Fix/MemLpGaugeHermiteSum.lean` | “Gaussian square integrability of the gauge of a Hermite sum” gives the set hypotheses of `memLp_gauge_hermite_sum` and the weight `exp(-‖x‖²/2)`. A proof comment explains that the proof does not use the stated von Neumann boundedness premise. |
| `Submission/GaussIsoperimetricViaEhrhard.lean` | `dens` identifies its Gaussian by the formula `exp(-π‖x‖²)`. |
| `Submission/GaussianChaos.lean` | “Orthogonality of finite Hermite sums” identifies `μ N` as the centered Gaussian probability measure of covariance `I` multiplied by `(2π)^(N/2)`. |
| `Submission/GaussianMeasure.lean` | “Gaussian mass on a finite-dimensional Euclidean space” and `gammaMass` give the density `exp(-π‖x‖²)` and integrate it over the preimage under scaling. |
| `Submission/Intrinsic.lean` | `isometry_translate_disjoint` specifies a linear isometric equivalence for transfer from the image lattice to the source. |
| `Submission/KConvexGauge.lean` | “First-chaos projection bound in the gauge of `K`” explains that `kconvex_gauge` applies `kconvex_scalar` to measurable maximizing fields in the polar of `K`. It cites Theorem 2.5 of Pisier's *The Volume of Convex Bodies and Banach Space Geometry* for the Gaussian projection bound. |
| `Submission/OneDim.lean` | “The `n = 0` and `n = 1` cases of the Reverse Minkowski theorem” credits Regev and Stephens-Davidowitz for the dimension-one result. `rho_le_three_halves_n1` gives the full-rank bound at scale `1/20` under the sublattice determinant condition. `theorem_1_2_n0` gives mass one at `t = 20`. `theorem_1_2_n1` gives the scale using `t = 10 (log 1 + 2) = 20` under the determinant condition. `theorem_1_2_small` states the common bound in dimensions zero and one. |
| `Submission/StableLattices.lean` | `half_ball_subset_voronoi_of_stable` states inclusion of the closed half-ball centered at zero. The note citing `rho_le_three_halves_of_gamma_ge` specifies full rank and positive scale for the comparison from Voronoi mass at least `2/3` to a lattice sum at most `3/2`. |
| `Submission/Voronoi.lean` | `voronoi` takes an integer submodule of a real inner-product space. |

### Statement credits, Hermite formulas and conventions

| File | Documentation changes |
| --- | --- |
| `ChallengeDeps.lean` | “Definitions for the reverse Minkowski theorem” traces `ReverseMinkowski.ρ`, `ReverseMinkowski.B` and `ReverseMinkowski.determinant` through LeanEval to the AnnalsChallenge source. It reproduces the AnnalsChallenge file's copyright notice and points to `NOTICE` for the LeanEval copyright. |
| `Submission.lean` | “The reverse Minkowski theorem” credits Hristova's AnnalsChallenge statement, identifies `theorem_1_2` in LeanEval, and points to `NOTICE` for the LeanEval copyright. |
| `Submission/Commons/Analysis/GaussianMeasure/hermite_derivative.lean` | `hermite_derivative_poly` gives the derivative `m · He_{m-1}` for `m > 0` and zero in degree zero. |
| `Submission/Commons/Analysis/GaussianMeasure/multivariate_hermite_orthogonal.lean` | `integral_prod_gaussian_volume` explains the product factorization for integrable coordinate factors with the Gaussian weight. For arbitrary factors, Lean's total Bochner integral gives zero to a nonintegrable integrand. |
| `Submission/Commons/Analysis/GaussianMeasure/ou_multivariate_hermite_eigenfunction.lean` | `integral_euclideanSpace_prod_coord_real` explains the unweighted product factorization for integrable coordinate functions and gives the same convention for arbitrary functions. |
| `Submission/Commons/Analysis/InnerProductSpace/fderiv_fderiv_comp_linearIsometryEquiv.lean` | `fderiv_fderiv_comp_linearIsometryEquiv` specifies `C²` regularity and gives the second derivative at the image point on the two image directions. |
| `Submission/Commons/Analysis/Measure/integral_smul_add_eq.lean` | `integral_smul_add_eq` states the substitution at positive scale for arbitrary `f` using the total Bochner integral. |
| `Submission/TFacts.lean` | `log_nat_nonneg` states nonnegativity of the real logarithm of a natural number and records `Real.log 0 = 0`. |

### Domains, conventions and source locators

| File | Documentation changes |
| --- | --- |
| `ChallengeDeps.lean` | The module header adds the article DOI. |
| `Submission.lean` | The module header adds the DOI and explains the dimension-zero scale. |
| `Submission/BConjDiagonal.lean` | `408` identifies the test product made integrable by local integrability of `g`. |
| `Submission/Boundary.lean` | `397` State the discrete stable submodule hypothesis and the two mass scales. |
| `Submission/Commons/Analysis/Fourier/gaussian_psf_core.lean` | The top notice records the use of `EuclideanSpace.real_norm_sq_eq` in `iso_ft_sqNormId`. `box_integral_tsum` states termwise integrability and summability of the norm integrals. `integrable_box_term` identifies the Fourier factor, Gaussian translate and invertible matrix. |
| `Submission/Commons/Analysis/Gaussian/gaussian_kernel_partial_bounds.lean` | `10` Name the kernel and distinguish the second spatial derivative from its positive majorant. |
| `Submission/Commons/Analysis/GaussianMeasure/ball_mass_ge_cdf_sub.lean` | `51, 171` Identify the ball decomposition and the tail bound. |
| `Submission/Commons/Analysis/GaussianMeasure/bobkov_maximum_mass_of_B_conjecture.lean` | `51, 493` Name the diagonal inequality and resolve its attribution. |
| `Submission/Commons/Analysis/GaussianMeasure/brascamp_lieb_truncated.lean` | `grad_add` requires differentiability for gradient additivity. `integrable_mul_exp_neg_potGrowth` states the regularity needed by the integrability lemma. `contDiff_condMean` states the smoothness and growth hypotheses for the conditional mean. `growth_fderiv_penalized` gives both directional derivative bounds. `integral_gaussian_translate_eq` locates translation invariance in the whole-space integral. `indicator_tendsto_of_mem_interior` makes convergence pointwise in `z`. |
| `Submission/Commons/Analysis/GaussianMeasure/ehrhard_functional_1d.lean` | The continuity heading names the heat-flow results up to time zero. Borell's heat-flow section gives the hypotheses for nonnegativity. `Bmix` and `EhrV` identify where `gphi` gives the Gaussian quantile. `supconv_le_one_sub` gives the mixing and cutoff ranges. |
| `Submission/Commons/Analysis/GaussianMeasure/ehrhard_inequality_one_convex.lean` | `14, 412` Give the Gaussian density explicitly. |
| `Submission/Commons/Analysis/GaussianMeasure/even_poincare_smooth_of_density_mean.lean` | The declaration docstring states the potential hypotheses and puts the zero-mean condition on the approximation targets. |
| `Submission/Commons/Analysis/GaussianMeasure/even_poincare_smooth_of_range_dense.lean` | `24` Summarize the weighted range approximation and energy premises. |
| `Submission/Commons/Analysis/GaussianMeasure/even_poincare_truncated_of_smooth.lean` | `18, 440` State regularity and polynomial growth in the whole-space premise. |
| `Submission/Commons/Analysis/GaussianMeasure/multivariate_hermite_orthogonal.lean` | `10` Summarize product integration and Hermite orthogonality. |
| `Submission/Commons/Geometry/Convex/John/john_ellipsoid.lean` | `263` State compactness, initial containment, and the contact inequality. |
| `Submission/Commons/GeometryOfNumbers/EllNorm/integral_norm_sq_toLpLin_gaussian.lean` | The header and declaration docstring specify a real `m × m` matrix. |
| `Submission/Commons/GeometryOfNumbers/EllNorm/lewis_ellNorm_max.lean` | `lewis_ellNorm_max` records trace equality at the maximizer. |
| `Submission/Commons/Lattice/Counting/finite_sublattices_gram_le.lean` | `268, 309` State the coordinate determinant bound and the finiteness result. |
| `Submission/Commons/Lattice/Counting/lattice_count_int.lean` | `1` Describe the specific premise changes recorded by the local notice. |
| `Submission/Commons/Lattice/Minkowski/bounded_basis_of_bounded_realizers.lean` | `135` State how half-integer ties round. |
| `Submission/Commons/Lattice/Minkowski/flag_basis.lean` | `27, 257` Specify the discrete lattice, real independence, and `Fin m` basis. |
| `Submission/Commons/Lattice/SuccessiveMinima/Basic.lean` | `13, 167` Require an admissible radius for the lower bound. |
| `Submission/Cvp.lean` | The top notice records replacing `simpa` with `simp` in `psi_eq_of_voronoi_interior`. `setIntegral_eq_interior_of_null_boundary` specifies the null boundary set. `setIntegral_eq_tsum_pieces` requires integrability for the decomposition over open Voronoi pieces. |
| `Submission/Disjointness.lean` | `voronoi_interior_disjoint` states the discreteness conditions and identifies the interior and nonzero translates. |
| `Submission/EllEllStar.lean` | The top notice records removing the direct `Mathlib` import. `sSup_inner_image_mul_eq` and `integral_sSup_inner_eq` state boundedness and origin symmetry for support identities. `ellSq_smul_of_nonneg` states nonnegative scaling for homogeneity. |
| `Submission/EpsVoronoi.lean` | `95, 142, 572` Give the radius bounds and the displacement hypothesis. |
| `Submission/Filtration.lean` | `ExtremalPair` explains equal ranks and failure of inclusion. `scaled_quot_subdet_ge_one` states primitivity and strict rank increase for quotient scaling. `segSlope` gives the zero value outside the segment range. |
| `Submission/Fix/HermiteProductDenseL2.lean` | `271` Give the unnormalized Gaussian weight. |
| `Submission/FundBody.lean` | The top notice records removing the direct imports of `Mathlib` and `Submission.VoronoiMeasure`. The comment above `scaled_measurable` identifies the scaling preimage. |
| `Submission/GaussianChaos.lean` | `100`, `108` and `142` identify the Euclidean codomain of the Hermite sums. |
| `Submission/Isotropic.lean` | `241` states the absolute-value bound. `336` identifies the two integrals being compared. `1020` gives the reciprocal lattice scale. |
| `Submission/IsotropicMass.lean` | `134, 199, 274, 286, 563` Correct the half-log, the derivative and proof route, the source numbering, and the distinct scales. |
| `Submission/KConvex.lean` | `454, 475, 531` Use gauge terminology and state the comparison and test-field hypotheses. |
| `Submission/KConvexGauge.lean` | The header and `kconvex_gauge` state the two-sided comparison by a linear equivalence, with `d ≥ 1`. |
| `Submission/MainStable.lean` | The header, `t`, and `t_pos` clarify the inverse scale and its value of `20` at dimension zero. |
| `Submission/OneDim.lean` | `theorem_1_2_small` gives the scale `1/20` in both dimensions. |
| `Submission/Poisson.lean` | `24, 374` Trace the integer-inner-product test and the imported dual reindexing. |
| `Submission/Prop72.lean` | `gamma_stable` and `RM_stable` give the dimension-zero scale. `theorem_1_2_large` states its full-rank and discreteness conditions and its scope in every dimension. |
| `Submission/QuotientLattice.lean` | The module header summarizes projection, discreteness and mass. `supMod` denotes the internal sum. |
| `Submission/SameGrad.lean` | The top notice records removing the direct imports of `Mathlib` and `Submission.Cvp`. `integral_eq_of_periodic`, `dist_sq_integral_eq_of_fundamentalDomain` and `cell_dist_integral_image_eq` give the set-integral convention for nonintegrable functions. `shapeH_curve_eq` keeps the matrix deformation in the Gaussian exponent. |
| `Submission/ShapeDeriv.lean` | `33, 406, 428, 485` State dimension and measurability premises. Distinguish the fixed-domain derivative from the image integral. |
| `Submission/StableBoundary.lean` | `25, 145` State the conditional bounds and the factor and host scales. |
| `Submission/StableClosure.lean` | `280, 311, 472, 505, 525` Replace unexplained proof labels with mathematical descriptions. |
| `Submission/StableOpen.lean` | `478` State the uniform Gram bound and its perturbation range. |
| `Submission/Uncrossing.lean` | `486` Resolve the determinant inequality citation. |
| `Submission/VoronoiMeasure.lean` | `26, 226, 569` Specify coverage, null overlap, and the mass bound’s source and scale. The comment on `rho_le_three_halves_of_gamma_ge` gives the density of the rescaled cell explicitly. |

## Pruned copy used by the supplement

The copy includes the declarations and imports used by the supplement.
The omitted declarations are listed below. Modified files carry notices
for the Lean 4.36 port, the proof selection and the proof changes.

### Local source changes for seven retained modules

These files use `module`, public imports and an exposed public section.
Each file carries a supplement modification notice and the Lean 4.36.0 port credit.

| File | Local source changes |
| --- | --- |
| `Submission/Commons/Analysis/GaussianMeasure/brascamp_lieb_truncated.lean` | The file drops `Mathlib` and four imports under `Submission.Commons.Analysis` (`Convex.convex_potential_one_dim_poincare`, `Convex.logconcave_marginal_prod`, `Convex.deriv2_nonneg_of_convexOn_real` and `Calculus.fderiv_comp_toLp_prod`). It imports the shared integral estimate directly. The retained proofs omit unused hypotheses and redundant steps. See the shared proofs and declaration inventory below. |
| `Submission/Commons/Analysis/GaussianMeasure/ehrhard_functional_1d.lean` | The file drops `Mathlib.Analysis.Calculus.DerivativeTest`, `Mathlib.Order.CompletePartialOrder`, `Submission.Commons.Analysis.Calculus.localMin_second_deriv_nonneg` and `Submission.Commons.MeasureTheory.Real.staircase_pointwise_bounds`. The proof uses the Minkowski section estimate for `0 < lam < 1`. The time bounds are given below. |
| `Submission/Commons/GeometryOfNumbers/EllNorm/lewis_ellNorm_max.lean` | The port adds `open scoped Pointwise`. The proof of `hasDerivAt_det_one_add_smul` uses `ite_eq_left` and `ite_eq_right` in place of `if_pos` and `if_neg`. The file drops the imports of `Mathlib` and `Submission.Commons.GeometryOfNumbers.minkowski_polar_lower`. The squared-gauge integrability proof uses `Commons.Measure.Integral.integrable_norm_sq_mul_exp_neg_pi` in place of `Commons.GeometryOfNumbers.integrable_norm_sq_exp_pi`. `continuous_ellSqGauss` and its call to `continuousOn_integral_gauge_sq_gaussian` omit compactness. `lewis_ellNorm_max` omits origin symmetry. The unused-variable linter setting comes from upstream. |
| `Submission/Commons/Lattice/Gaussian/orthFam_mass_prod.lean` | The file omits the upstream `set_option maxHeartbeats 0` directive and compiles within Lean's default heartbeat limit. |
| `Submission/Filtration.lean` | The file drops the `Mathlib` import and imports `finrank_sup_add_finrank_inf_eq_of_discrete` for the rank identity. It uses the shared `Commons.Lattice.Discrete.discreteTopology_of_le`, replaces `simpa` with `simp` in `discrete_smulLattice_inst`, `stable_sup_fin`, `inf_eq_bot_of_orthogonal` and `le_interLattice_of_primitive`, prefixes the unused existential binder `_hMle` and omits `hdM'` from `simp [hM'le]` in `exists_det_minimizer_rank`, and drops the unused `hx` binding in `extremal_vtx_consecutive`. `quotScale` drops `[DiscreteTopology ℒ']` and `[DiscreteTopology ℒ]` while keeping `[DiscreteTopology ↥(quotLattice ℒ (realSpan ℒ'))]`. `det_intermediate_mul` drops the discreteness instances for the host and the entire quotient. `in_cand_of_det_le` drops the ambient lattice, its discreteness and the inclusion in it. `reflect_above_line` drops `c < r` and `r < d`. `uncrossing_log` drops the host discreteness instance. `detMinimizer_rank_sup_gt` drops `[DiscreteTopology M']` and `Module.finrank ℤ M' ≤ r`. |
| `Submission/QuotientLattice.lean` | `prim_proj_zero` drops the ambient lattice parameter and `Primitive ℒ' ℒ`. `cosetTo` drops `S = realSpan ℒ'`. `discrete_quotLattice` drops `[DiscreteTopology ℒ']`. `finrank_le_of_le` drops the two freeness instances and `[Module.Finite ℤ ℒ']`. The file uses `ReverseMinkowski.ρ` directly. The import changes are given below. |
| `Submission/ShapeDeriv.lean` | The file omits the upstream `set_option maxHeartbeats 0` directive and compiles within Lean's default heartbeat limit. See the shared definitions and declaration inventory below for the pruned declarations. |

### Shared imports and hypotheses

`Submission/SubLattice.lean` imports the linear independence theorem it uses.
The retained proof helpers also omit
unused premises and section instances. The uniform bound on lattice
coefficients allows any real radius. Its Voronoi-cell application uses
two nonnegative radii. The Brascamp–Lieb helper omits an
unused pointwise bound at the fixed slice height `y₀`.
The Mehler integrability and contraction arguments share
`mehler_square_integrable_and_le` in
`Submission/Commons/Analysis/GaussianMeasure/mehler_operator_contraction_l2.lean`.
`Submission/KConvexL2.lean` uses one square-integrability proof for each
Gaussian coordinate. The Urysohn and bounded basis files reuse the
imported bounds for support functions and Euclidean dimension.
In the Ehrhard argument, the negative spatial tail estimate,
`heatFlow_uniform_small`, and `EhrV_inf` allow every real terminal time
`T` with time in the interval [0,T]. This interval contains only zero at
`T = 0` and is empty for negative `T`. The parabolic minimum principle
keeps its positive terminal-time domain.

`Submission/Commons/Analysis/GaussianMeasure/l2_cauchy_schwarz_grad.lean`
retains the upstream theorem `Commons.Analysis.GaussianMeasure.weighted_cauchy_schwarz`
and supplies `Commons.Analysis.GaussianMeasure.sq_integral_mul_le_integral_sq_mul_meas`.
`Submission/BConjDiagonal.lean` uses the first theorem. The Brascamp–Lieb proofs use
the second. The Mehler contraction module imports the file and uses the second theorem
in `mehler_square_integrable_and_le`. The square-integrability proof in
`Submission/Fix/IntegrableMehlerSq.lean` imports the contraction module and uses
that shared Mehler lemma. The distinct upstream theorem
`Commons.Analysis.GaussianMeasure.l2_cauchy_schwarz_grad` is omitted.

The Gaussian coordinate moments use the existing quadratic-moment theorem.
The remaining Gaussian integrability calls use the general Gaussian theorem.
The following repeated import lines are omitted.

| File | Imported modules whose repeated lines were removed |
| --- | --- |
| `Submission/QuotientLattice.lean` | `Submission.Commons.LinearAlgebra.Projection.linearIndependent_proj_complement`, `Submission.Commons.LinearAlgebra.Independence.linearIndependent_of_ambient` |
| `Submission/KConvex.lean` | `Submission.Commons.GeometryOfNumbers.EllNorm.sSup_inner_image_eq_gauge_polar` |
| `Submission/Uncrossing.lean` | `Submission.Commons.LinearAlgebra.Matrix.det_mono_posSemidef_sub`, `Submission.Commons.Analysis.InnerProductSpace.gram_sub_gram_of_contraction` |

`Submission/QuotientLattice.lean` also drops the imports of `Mathlib`,
`Submission.Poisson`, `Submission.VoronoiMeasure`,
`Submission.Commons.Lattice.PoissonSummation.lattice_psf` and
`Submission.Commons.Lattice.Module.basis_extension_pure`. Neither of the two
repeated imports for this file appears in the retained module.

`Submission.StableOpen` imports the full-rank criterion directly
from `Submission.MainStable`. The reflection proof in
`Submission/Commons/Analysis/GaussianMeasure/laplacian_weighted_comp_neg.lean`
omits the Borel-space import and its namespace opening.
`Submission.BConjDiagonal` obtains those definitions through its
measurable Lp imports.

The upstream licence, applicable attribution notices, and copyright headers are preserved.

The selection checks compiled theorem types and proof values,
elaborated source references, typeclass instances and simplifier
registrations. It retains declarations that supply attributes or that
the proof or verification sources still reference.

The removals below are relative to the Lean 4.36 port described above.
The original upstream source still comes from the two commits listed
above.

### Shared definitions and proofs

- Local notation for `EuclideanSpace ℝ (Fin n)` replaces
  `Commons.Analysis.Fourier.EuE`, `Commons.Analysis.GaussianMeasure.E`,
  `Commons.Lattice.Counting.Eu`, `Commons.Lattice.Determinant.Eu`,
  `Commons.Lattice.Discrete.E`, `Commons.Lattice.Minkowski.EuBB`,
  `Commons.Lattice.Minkowski.bbbr.EuBB`, `Commons.Lattice.PoissonSummation.Eu`,
  `Commons.Lattice.PoissonSummation.lmassE` and `Commons.Lattice.PoissonSummation.lsmE`.
  The shifted-mass proof uses local notation for the real span in place
  of `Commons.Lattice.PoissonSummation.lsmSpan`.
- `Submission.Poisson.rhoVal` and `Submission.QuotientLattice.mass` use
  `ReverseMinkowski.ρ` directly. `Submission.Poisson.IsInt` uses
  `Commons.Lattice.PoissonSummation.IntZ` directly.
- `Submission.ShapeDeriv.fA` is replaced by `Submission.ShapeDeriv.mvec`.
  `Submission.StableOpen.csMatℤ` is replaced by
  `Commons.Lattice.Counting.famMatrix`.
- The Hermite integral proof uses `hermMulti` in place of `hermPoly`.
  `ehrhard_inequality_one_convex.lean` uses the existing `gaussMeasure`
  in place of the removed `gauss1`, and renames `integral_gauss1` to
  `integral_gauss_density`, proved from `gaussMeasure_integral`.
- The full-rank criterion and the transport proof use
  `Commons.Lattice.Discrete.finrank_span_eq_finrank`. The alias theorem
  `Submission.Transport.realSpan_finrank` is removed.
- The Brascamp–Lieb proof uses the measure-parametric
  `Commons.Analysis.GaussianMeasure.sq_integral_mul_le_integral_sq_mul_meas`
  with Lebesgue measure. The real-only duplicate file and theorem
  `Submission/Commons/Analysis/Integral/sq_integral_mul_le_integral_sq_mul.lean`
  and `Commons.Analysis.Integral.sq_integral_mul_le_integral_sq_mul` are omitted.
- The real-valued local mollification estimate follows from the
  vector-valued estimate by an isometric inclusion. The private lemma
  `norm_sq_ofReal_cast_local` is omitted.
- `Submission.Filtration.hull_of_minimizers` is omitted. The proofs using
  `lmassCoordFun_apply` and `pre_zero` use those equations by definition.

The hypotheses on volume positivity, integrability, convexity,
differentiability, parity, derivative growth and the upper bound on the
deleted vertex index are omitted where the proofs do not use them. The
affected declarations are `growth_fderiv2_logLaplace`,
`brascamp_lieb_one_dim_sharp`, `fderiv_moll_weakGrad`,
`fderiv_mollS_weakGrad`, `ehrhard_inequality_one_convex`,
`even_poincare_smooth_of_range_dense`, `even_poincare_smooth_of_density_mean`,
`laplacian_weighted_comp_neg`, `memLp_weightedLaplacian_c2`,
`integral_smul_add_eq`, `delChain`, `delChain_lt`, `delChain_ge`,
`segBelow_del_before` and `segBelow_del_after`.

The diagonal change of variables for an arbitrary integrand is proved in
`Submission/Commons/Analysis/GaussianMeasure/integral_diag_image.lean`.
The Gaussian formula is an instance of it, and the even Poincaré proof
imports the same formula. The diagonal map, injectivity and norm identities
are defined in the same file.

The vector mollification proof keeps `lintegral_ofReal_eq_one` and imports
`map_sub_prod_absolutelyContinuous` from its renamed module.
The upstream file
`Submission/Commons/Analysis/Convolution/aemeasurable_uncurry_ofReal_mul_enorm_sq.lean`
is retained at
`Submission/Commons/Analysis/Convolution/map_sub_prod_absolutelyContinuous.lean`.
The unused complex-scalar route is omitted. This removes
`tendsto_lintegral_convolution_sub_sq.lean`, `enorm_convolution_sub_le.lean`,
and the theorem `aemeasurable_uncurry_ofReal_mul_enorm_sq` from the renamed file.
The omitted declarations in the two removed files are
`ofReal_norm_sq_eq`, `tendsto_lintegral_translate_sub`,
`tendsto_lintegral_convolution_sub_sq`, `lintegral_enorm_rpow_two_lt_top`,
`ae_lintegral_enorm_mul_enorm_rpow_two_lt_top`,
`ae_integrable_smul_convolution` and `enorm_convolution_sub_le`.
The scalar mollification proof imports the integral identity for linear
isometries, and the weighted energy proof imports its bump function,
derivative and dual space facts directly.

The shifted Gaussian mass proof uses `coord_latticeComb` and
`normSq_latticeComb` from the lattice Poisson proof. It omits
`lmass_coord_of_basis`, `lmassCoordFun` and `lmass_norm_sq`.
The shifted sum and the Hermite norm formula use
`EuclideanSpace.real_norm_sq_eq` in place of `lmass_norm_sq_sum_sq`
and `norm_sq_eq_sum_sq`.

The bounded basis and quotient proofs share
`Commons.Lattice.Discrete.fullrank_finrank` and `proj_orth_eq_zero_of_mem`.
This removes `Submission.QuotientLattice.fullrank_finrank`,
`finrank_lattice_euclid`, `starProjection_orthogonal_eq_zero_of_mem`
and `proj_orth_eq_zero_of_mem'` from their original locations.
`Submission.StableOpen` drops the import of `Submission.Transport`.
The unused `rho_eq_ambient_sum`, `continuous_gradF`,
`integrable_condMean_mul_sliceMass` and `integrable_condMean_mul_exp_neg_marg`
are omitted.

The subtraction pushforward proof imports `Mathlib.MeasureTheory.Measure.Haar.OfBasis`.
It drops the C-star, measurable `Lp`, and integrability imports.
`Submission.VoronoiMeasure` drops the import of `ChallengeDeps`.

The Fourier, pure-sublattice, and integer-sublattice counts use local notation for coordinate functions
in place of `Commons.Analysis.Fourier.ZpowSummableGaussMatrix.E` and
`Commons.Lattice.Counting.E` and `Q`. The filtration uses
`Commons.Geometry.LowerHull.chord` in place of `Submission.Filtration.chordv`.

The Gaussian analysis uses one coordinate domination proof for the
local and fundamental boxes in `gaussian_psf_core.lean`. The five
estimates in `gaussian_kernel_partial_bounds.lean` use one bound for
two monomials times the Gaussian. The helpers `one_le_w`, `sq_le_w`,
`pow4_le_w` and `abs_le_w` are omitted.

In `brascamp_lieb_truncated.lean`, the inverse Hessian uses the inverse
family continuity theorem. The two limits of the slice mass use the
same Gaussian comparison. Reflection of the argument gives the
negative Gaussian tail from the positive tail. The two growth
transfer lemmas share the power bound for the norm after applying
`WithLp.toLp`.

The left half-line integral in `integrableOn_deriv2_exp_neg_div_sq.lean`
uses reflection and the right half-line theorem. Its direct proofs of
the derivative, integral bound and convergence are omitted. The file
imports the right half-line theorem, the derivative rule for
reflection and the measure-preserving reflection of Lebesgue measure.

In `Submission/Poisson.lean`, the covolume formula uses
`abs_det_reindexed_eq_det`. The latter omits its unused construction
of the coordinate matrix from a reindexed basis.

The Fourier files share `Commons.Analysis.Fourier.intToReal` in
`zpow_summable_gauss_matrix.lean`. The specialized definition
`Commons.Analysis.Fourier.ZpowSummableGaussMatrix.intVec` is omitted.
The shifted mass proof uses local notation in place of
`Commons.Lattice.PoissonSummation.lsmCoord`.

The shared `WithLp.toLp` norm bound omits the inner product instance.
The two polar integrals use one proof for positively homogeneous
functions. The interior Voronoi proof uses one ball argument after
bounding the slack in each lattice constraint. The distance and
integrand oscillation proofs share the norm bound for the scaled
Voronoi cell. The trace-zero argument uses symmetry under scaling
and subtraction in place of entrywise proofs for the two matrices.

### Excluded upstream files

These 34 upstream proof files have no counterpart in the supplement.
The renamed convolution file is listed above.

- `Submission/Commons/Analysis/Calculus/FDeriv/hessianWithin_eq_hessian.lean`
- `Submission/Commons/Analysis/Calculus/fderiv_comp_toLp_prod.lean`
- `Submission/Commons/Analysis/Calculus/localMin_second_deriv_nonneg.lean`
- `Submission/Commons/Analysis/Convex/convex_mollification_exists.lean`
- `Submission/Commons/Analysis/Convex/convex_potential_one_dim_poincare.lean`
- `Submission/Commons/Analysis/Convex/logconcave_marginal_prod.lean`
- `Submission/Commons/Analysis/Convolution/contDiff_integral_smul_sub.lean`
- `Submission/Commons/Analysis/Convolution/enorm_convolution_sub_le.lean`
- `Submission/Commons/Analysis/Convolution/tendsto_lintegral_convolution_sub_sq.lean`
- `Submission/Commons/Analysis/Gaussian/euclidean_gaussian_integral_pi.lean`
- `Submission/Commons/Analysis/GaussianMeasure/gaussian_ball_quantile_asymptotic.lean`
- `Submission/Commons/Analysis/GaussianMeasure/integral_gauge_sq_exp_pi_eq.lean`
- `Submission/Commons/Analysis/InnerProductSpace/exteriorPower_norm_wedge_le_prod.lean`
- `Submission/Commons/Analysis/InnerProductSpace/norm_iMulti_orthonormal.lean`
- `Submission/Commons/Analysis/InnerProductSpace/weighted_cauchy_schwarz.lean`
- `Submission/Commons/Analysis/Integral/sq_integral_mul_le_integral_sq_mul.lean`
- `Submission/Commons/Analysis/MeasureTheory/lintegral_ofReal_le_of_tendsto_of_nonneg.lean`
- `Submission/Commons/Analysis/Sobolev/integral_heatKernel_conv_mul_self.lean`
- `Submission/Commons/Geometry/Convex/john_frame.lean`
- `Submission/Commons/GroupTheory/Hopfian/finite_addSubgroups_of_index_le.lean`
- `Submission/Commons/Lattice/Counting/card_inter_closedBall_tendsto.lean`
- `Submission/Commons/Lattice/Counting/finite_sublattices_int.lean`
- `Submission/Commons/Lattice/Minkowski/ball_packing.lean`
- `Submission/Commons/Lattice/Minkowski/closedBall_packing.lean`
- `Submission/Commons/Lattice/Minkowski/covol_span_wedge.lean`
- `Submission/Commons/Lattice/Minkowski/covolume_eq_of_eq.lean`
- `Submission/Commons/Lattice/Minkowski/covolume_le_covolume_of_le.lean`
- `Submission/Commons/Lattice/Minkowski/lower_product_bound.lean`
- `Submission/Commons/LinearAlgebra/ExteriorPower/iMulti_det_smul.lean`
- `Submission/Commons/Measure/Integral/integrable_exp_neg_mul_sq_norm_scaled.lean`
- `Submission/GaugeNormed.lean`
- `Submission/GaussIsoperimetricBlowup.lean`
- `Submission/Helpers.lean`
- `Submission/TailBounds.lean`

### Excluded upstream declarations

This list gives 553 removals. The two sections that follow give
63 consolidations and one declaration made local. Together they
record 617 source removals. Entries give the original source file
and qualified name. They mark visibility where it distinguishes
declarations.

- `Submission/BConjDiagonal.lean`
  - `Commons.Analysis.GaussianMeasure.BCD.cplxF`
  - `Commons.Analysis.GaussianMeasure.BCD.cplxF_apply`
  - `Commons.Analysis.GaussianMeasure.BCD.cut_le_one`
  - `Commons.Analysis.GaussianMeasure.BCD.cut_tendsto`
  - `Commons.Analysis.GaussianMeasure.BCD.cut_zero`
  - `Commons.Analysis.GaussianMeasure.BCD.fderiv_cplxF`
  - `Commons.Analysis.GaussianMeasure.BCD.laplacian_cplxF`
  - `Commons.Analysis.GaussianMeasure.BCD.memLp_gmu_integrable`
  - `Commons.Analysis.GaussianMeasure.BCD.sum_fderiv_mul_eq_inner`
- `Submission/CellGamma.lean`
  - `Submission.CellGamma.box_mem_nhds`
  - `Submission.CellGamma.continuousAt_gammaMass_of_matrix`
  - `Submission.CellGamma.gammaMass_tendsto_of_lattices`
  - `Submission.CellGamma.stable_seq_repr_in_compact`
- `Submission/CellTransport.lean`
  - `voronoi_cylinder`
- `Submission/Commons/Analysis/Calculus/FDeriv/hessianWithin_add_quadratic.lean`
  - `Commons.Analysis.Calculus.FDeriv.hessianWithin_add_quadratic`
- `Submission/Commons/Analysis/Calculus/FDeriv/hessianWithin_eq_hessian.lean`
  - `Commons.Analysis.Calculus.FDeriv.hessianWithin_eq_hessian`
- `Submission/Commons/Analysis/Calculus/fderiv_comp_toLp_prod.lean`
  - `Commons.Analysis.Calculus.fderiv_comp_toLp_prod`
  - `Commons.Analysis.Calculus.hasFDerivAt_toLp_prod_slice`
- `Submission/Commons/Analysis/Calculus/laplacian_comp_add_smul.lean`
  - `Commons.Analysis.Calculus.iteratedFDeriv_two_comp_add_clm`
  - `Commons.Analysis.Calculus.laplacian_comp_add_smul`
- `Submission/Commons/Analysis/Calculus/localMin_second_deriv_nonneg.lean`
  - `Commons.Analysis.Calculus.localMin_second_deriv_nonneg`
- `Submission/Commons/Analysis/Calculus/smoothTransition_radial_iteratedFDeriv_bound.lean`
  - `Commons.Analysis.Calculus.smoothTransition_radial_iteratedFDeriv_bound`
- `Submission/Commons/Analysis/Convex/brascamp_lieb_one_dim_sharp.lean`
  - `Commons.Analysis.Convex.arithA`
  - `Commons.Analysis.Convex.arithD`
- `Submission/Commons/Analysis/Convex/convex_mollification_exists.lean`
  - `Commons.Analysis.Convex.ccBump`
  - `Commons.Analysis.Convex.ccBump_rOut_tendsto`
  - `Commons.Analysis.Convex.ccMoll`
  - `Commons.Analysis.Convex.ccMoll_contDiff`
  - `Commons.Analysis.Convex.ccMoll_convex`
  - `Commons.Analysis.Convex.ccMoll_eq_convolution`
  - `Commons.Analysis.Convex.ccMoll_ge`
  - `Commons.Analysis.Convex.ccMoll_tendsto`
  - `Commons.Analysis.Convex.ccU`
  - `Commons.Analysis.Convex.convexOn_integral_shift`
  - `Commons.Analysis.Convex.convex_mollification_exists`
  - `Commons.Analysis.Convex.integrable_bump_comp`
  - `Commons.Analysis.Convex.integral_even_shift`
  - `Commons.Analysis.Convex.le_integral_shift`
- `Submission/Commons/Analysis/Convex/convex_potential_one_dim_poincare.lean`
  - `Commons.Analysis.Convex.BL1D.amgm_pi`
  - `Commons.Analysis.Convex.BL1D.brascamp_lieb_of_C2`
  - `Commons.Analysis.Convex.BL1D.deriv_sq_ge`
  - `Commons.Analysis.Convex.BL1D.exists_deriv_eq_zero_of_le`
  - `Commons.Analysis.Convex.BL1D.exp_neg_convex_sub_sq_integrable`
  - `Commons.Analysis.Convex.BL1D.hardy_C2`
  - `Commons.Analysis.Convex.BL1D.hardy_range`
  - `Commons.Analysis.Convex.BL1D.ho_bound`
  - `Commons.Analysis.Convex.BL1D.integral_sq_sub_const_mul`
  - `Commons.Analysis.Convex.BL1D.integral_sub_const_mul`
  - `Commons.Analysis.Convex.BL1D.interior_nonempty_of_convex_of_measure_ne_zero`
  - `Commons.Analysis.Convex.BL1D.interval_exhaustion_convex`
  - `Commons.Analysis.Convex.BL1D.pointwise1`
  - `Commons.Analysis.Convex.BL1D.pointwise2`
  - `Commons.Analysis.Convex.BL1D.secant_lower_left`
  - `Commons.Analysis.Convex.BL1D.secant_lower_right`
  - `Commons.Analysis.Convex.BL1D.slope_bound_le`
  - `Commons.Analysis.Convex.BL1D.tendsto_intervalIntegral_of_exhaustion`
  - `Commons.Analysis.Convex.BL1D.transfer_interval`
  - `Commons.Analysis.Convex.convex_potential_one_dim_poincare`
- `Submission/Commons/Analysis/Convex/logconcave_marginal_prod.lean`
  - `Commons.Analysis.Convex.logconcave_marginal_prod`
- `Submission/Commons/Analysis/Convex/prekopa_leindler_inequality.lean`
  - `Commons.Analysis.Convex.bm_compact_aux`
  - `Commons.Analysis.Convex.mem_vadd_iff`
  - `Commons.Analysis.Convex.prekopa_leindler_pi`
  - `Commons.Analysis.Convex.volume_vadd`
- `Submission/Commons/Analysis/Convolution/contDiff_integral_smul_sub.lean`
  - `Commons.Analysis.Convolution.contDiff_integral_smul_sub`
  - `Commons.Analysis.Convolution.eq_zero_of_contDiff_top_of_hasCompactSupport`
- `Submission/Commons/Analysis/Convolution/tendsto_lintegral_translate_sub_vec.lean`
  - `Commons.Analysis.Convolution.tendsto_lintegral_translate_sub_vec`
- `Submission/Commons/Analysis/Fourier/gaussian_psf_core.lean`
  - `Commons.Analysis.Fourier.box01`
  - `Commons.Analysis.Fourier.exp_neg_pi_mul_nonpos_le_one`
  - `Commons.Analysis.Fourier.norm_cgauss_le`
  - `Commons.Analysis.Fourier.rgauss_nonneg`
  - `Commons.Analysis.Fourier.sqNormId_eq_coordDot`
  - `Commons.Analysis.Fourier.sqNormId_intToReal`
  - `Commons.Analysis.Fourier.sqNormMat_eq_coordDot`
  - `Commons.Analysis.Fourier.sqNormMat_mul`
- `Submission/Commons/Analysis/Gaussian/euclidean_gaussian_integral_pi.lean`
  - `Commons.Analysis.Gaussian.euclidean_gaussian_integral_pi`
- `Submission/Commons/Analysis/GaussianMeasure/B_conj_of_even_poincare.lean`
  - `Commons.Analysis.GaussianMeasure.continuous_diagMap`
  - `Commons.Analysis.GaussianMeasure.isClosed_image_diagMap`
  - `Commons.Analysis.GaussianMeasure.qC_one_le`
  - `Commons.Analysis.GaussianMeasure.qE_pos`
  - `Commons.Analysis.GaussianMeasure.qS_nonneg`
  - `Commons.Analysis.GaussianMeasure.qV_nonneg`
- `Submission/Commons/Analysis/GaussianMeasure/ball_mass_ge_cdf_sub.lean`
  - `Commons.Analysis.GaussianMeasure.coord_tail`
  - `Commons.Analysis.GaussianMeasure.coord_tail_set`
  - `Commons.Analysis.GaussianMeasure.gaussian_ball_tail_ge_one_dim`
- `Submission/Commons/Analysis/GaussianMeasure/bobkov_maximum_mass_of_B_conjecture.lean`
  - `Commons.Analysis.GaussianMeasure.mvec_diagonal'`
- `Submission/Commons/Analysis/GaussianMeasure/brascamp_lieb_truncated.lean`
  - `Commons.Analysis.GaussianMeasure.bl_cut_stage`
  - `Commons.Analysis.GaussianMeasure.bl_final`
  - `Commons.Analysis.GaussianMeasure.brascamp_lieb_truncated`
  - `Commons.Analysis.GaussianMeasure.condCov_comm`
  - `Commons.Analysis.GaussianMeasure.condCov_self`
  - `Commons.Analysis.GaussianMeasure.condMeanDeriv_mul_sliceMass`
  - `Commons.Analysis.GaussianMeasure.condMeanDeriv_sq_mul_sliceMass_le`
  - `Commons.Analysis.GaussianMeasure.condMean_add`
  - `Commons.Analysis.GaussianMeasure.condMean_const`
  - `Commons.Analysis.GaussianMeasure.contDiff_penPot`
  - `Commons.Analysis.GaussianMeasure.continuousAt_integral_slice_of_growth`
  - `Commons.Analysis.GaussianMeasure.continuous_grad_of_contDiff`
  - `Commons.Analysis.GaussianMeasure.continuous_hessInv_energy`
  - `Commons.Analysis.GaussianMeasure.cut_eq_one`
  - `Commons.Analysis.GaussianMeasure.d2Y_exp_neg`
  - `Commons.Analysis.GaussianMeasure.dY_const`
  - `Commons.Analysis.GaussianMeasure.dY_eq_deriv`
  - `Commons.Analysis.GaussianMeasure.dY_neg`
  - `Commons.Analysis.GaussianMeasure.hessInv_nonneg`
  - `Commons.Analysis.GaussianMeasure.hessian_comp_toLp`
  - `Commons.Analysis.GaussianMeasure.hgrowth_const`
  - `Commons.Analysis.GaussianMeasure.hgrowth_dY`
  - `Commons.Analysis.GaussianMeasure.hpt_bound`
  - `Commons.Analysis.GaussianMeasure.integrable_H_mul_dYF`
  - `Commons.Analysis.GaussianMeasure.integrable_alpha1_mul_sliceMass`
  - `Commons.Analysis.GaussianMeasure.integrable_dY_exp_neg`
  - `Commons.Analysis.GaussianMeasure.integrable_slice_integral`
  - `Commons.Analysis.GaussianMeasure.integral_pgaus`
  - `Commons.Analysis.GaussianMeasure.line`
  - `Commons.Analysis.GaussianMeasure.norm_le_toLp_norm`
  - `Commons.Analysis.GaussianMeasure.norm_smul_sq_div`
  - `Commons.Analysis.GaussianMeasure.penRatio_le_one`
  - `Commons.Analysis.GaussianMeasure.pgaus`
  - `Commons.Analysis.GaussianMeasure.pgaus_cont`
  - `Commons.Analysis.GaussianMeasure.pgaus_int`
  - `Commons.Analysis.GaussianMeasure.pgaus_nonneg`
  - `Commons.Analysis.GaussianMeasure.pgaus_pos`
  - `Commons.Analysis.GaussianMeasure.quad_fderiv`
  - `Commons.Analysis.GaussianMeasure.sliceGrowth_valGrowth`
  - `Commons.Analysis.GaussianMeasure.sliceMass_ge_exp`
  - `Commons.Analysis.GaussianMeasure.slice_integral_bound`
- `Submission/Commons/Analysis/GaussianMeasure/creation_energy_bound_even_of_smooth.lean`
  - `Commons.Analysis.GaussianMeasure.continuous_kern_comp`
  - `Commons.Analysis.GaussianMeasure.hasCompactSupport_kern_comp`
  - `Commons.Analysis.GaussianMeasure.moll_tendsto`
  - `Commons.Analysis.GaussianMeasure.tsupport_kern_sub_subset`
- `Submission/Commons/Analysis/GaussianMeasure/ehrhard_functional_1d.lean`
  - `Commons.Analysis.GaussianMeasure.Chat`
  - `Commons.Analysis.GaussianMeasure.Chat_deriv_t_eq`
  - `Commons.Analysis.GaussianMeasure.Chat_deriv_x_eq`
  - `Commons.Analysis.GaussianMeasure.Chat_deriv_y_eq`
  - `Commons.Analysis.GaussianMeasure.Chat_hasDerivAt_slice`
  - `Commons.Analysis.GaussianMeasure.Chat_hasDerivAt_t`
  - `Commons.Analysis.GaussianMeasure.Chat_hasDerivAt_x`
  - `Commons.Analysis.GaussianMeasure.Chat_hasDerivAt_y`
  - `Commons.Analysis.GaussianMeasure.Chat_lower`
  - `Commons.Analysis.GaussianMeasure.Chat_nonneg_of_continuous`
  - `Commons.Analysis.GaussianMeasure.Chat_nonneg_of_continuous_interior`
  - `Commons.Analysis.GaussianMeasure.Chat_slice_deriv_eq`
  - `Commons.Analysis.GaussianMeasure.Chat_slice_second_deriv_eq`
  - `Commons.Analysis.GaussianMeasure.Chat_slice_second_eq`
  - `Commons.Analysis.GaussianMeasure.Chat_zero_nonneg`
  - `Commons.Analysis.GaussianMeasure.IsNice`
  - `Commons.Analysis.GaussianMeasure.IsNice.abs_le`
  - `Commons.Analysis.GaussianMeasure.IsNice.mem`
  - `Commons.Analysis.GaussianMeasure.U_bounds`
  - `Commons.Analysis.GaussianMeasure.U_deriv_deriv_x_eq`
  - `Commons.Analysis.GaussianMeasure.U_deriv_t_eq`
  - `Commons.Analysis.GaussianMeasure.U_deriv_x_eq`
  - `Commons.Analysis.GaussianMeasure.U_deriv_x_eq'`
  - `Commons.Analysis.GaussianMeasure.U_hasDerivAt_t`
  - `Commons.Analysis.GaussianMeasure.U_hasDerivAt_x`
  - `Commons.Analysis.GaussianMeasure.U_hasDerivAt_xx`
  - `Commons.Analysis.GaussianMeasure.U_pde`
  - `Commons.Analysis.GaussianMeasure.continuousOn_Chat`
  - `Commons.Analysis.GaussianMeasure.continuousOn_U`
  - `Commons.Analysis.GaussianMeasure.eh_nice_of_boundary`
  - `Commons.Analysis.GaussianMeasure.gPhi_deriv`
  - `Commons.Analysis.GaussianMeasure.gphiD2_U_eq`
  - `Commons.Analysis.GaussianMeasure.gphiD2_eq`
  - `Commons.Analysis.GaussianMeasure.gphiD_eq`
  - `Commons.Analysis.GaussianMeasure.gphiD_pos`
  - `Commons.Analysis.GaussianMeasure.heatFlow_mono_simple`
  - `Commons.Analysis.GaussianMeasure.hp_of_hcond`
  - `Commons.Analysis.GaussianMeasure.localMin_second_deriv_nonneg_of_continuous`
  - `Commons.Analysis.GaussianMeasure.tendsto_gphi_nhdsGT_zero_atBot`
  - `Commons.Analysis.GaussianMeasure.tendsto_gphi_nhdsWithin_zero`
- `Submission/Commons/Analysis/GaussianMeasure/even_poincare_smooth_of_range_dense.lean`
  - `Commons.Analysis.GaussianMeasure.polyGrowth_const`
  - `Commons.Analysis.GaussianMeasure.polyGrowth_sub`
- `Submission/Commons/Analysis/GaussianMeasure/even_poincare_truncated_of_smooth.lean`
  - `Commons.Analysis.GaussianMeasure.penG_neg`
- `Submission/Commons/Analysis/GaussianMeasure/gaussian_ball_quantile_asymptotic.lean`
  - `Commons.Analysis.GaussianMeasure.abs_div_sub_one_lt`
  - `Commons.Analysis.GaussianMeasure.abs_tail_eq`
  - `Commons.Analysis.GaussianMeasure.coord_abs_tail`
  - `Commons.Analysis.GaussianMeasure.coord_tail`
  - `Commons.Analysis.GaussianMeasure.coord_tail_set`
  - `Commons.Analysis.GaussianMeasure.exp_prod`
  - `Commons.Analysis.GaussianMeasure.gaussian_ball_quantile_asymptotic`
  - `Commons.Analysis.GaussianMeasure.gaussian_ball_split`
  - `Commons.Analysis.GaussianMeasure.gaussian_ball_tail_ge_one_dim`
  - `Commons.Analysis.GaussianMeasure.gaussian_ball_tail_upper_aux`
  - `Commons.Analysis.GaussianMeasure.integrable_gaussian` (private)
  - `Commons.Analysis.GaussianMeasure.integrable_gaussian_fin`
  - `Commons.Analysis.GaussianMeasure.main_bound`
  - `Commons.Analysis.GaussianMeasure.nrm_sq` (private)
  - `Commons.Analysis.GaussianMeasure.setIntegral_toLp`
  - `Commons.Analysis.GaussianMeasure.tendsto_pow_mul_exp_neg_mul_sq_atTop`
  - `Commons.Analysis.GaussianMeasure.volumeReal_box`
- `Submission/Commons/Analysis/GaussianMeasure/gaussian_integration_by_parts.lean`
  - `Commons.Analysis.GaussianMeasure.gaussian_integration_by_parts`
  - `Commons.Analysis.GaussianMeasure.hasDerivAt_gaussianWeight`
- `Submission/Commons/Analysis/GaussianMeasure/gaussian_smoothing_lipschitz.lean`
  - `Commons.Analysis.GaussianMeasure.gaussian_smoothing_lipschitz`
  - `Commons.Analysis.GaussianMeasure.integrable_gauss_smoothing_shift`
  - `Commons.Analysis.GaussianMeasure.integral_gauss_smoothing_shift`
- `Submission/Commons/Analysis/GaussianMeasure/heatFlow_contdiff.lean`
  - `Commons.Analysis.GaussianMeasure.HeatFlow.continuous_D1`
- `Submission/Commons/Analysis/GaussianMeasure/heatFlow_heat_eq.lean`
  - `Commons.Analysis.GaussianMeasure.integrable_q_mul_K_u`
- `Submission/Commons/Analysis/GaussianMeasure/hermite_derivative.lean`
  - `Commons.Analysis.GaussianMeasure.hermite_derivative`
- `Submission/Commons/Analysis/GaussianMeasure/integral_gauge_sq_exp_pi_eq.lean`
  - `Commons.Analysis.GaussianMeasure.integral_gauge_sq_exp_pi_eq`
- `Submission/Commons/Analysis/GaussianMeasure/l2_cauchy_schwarz_grad.lean`
  - `Commons.Analysis.GaussianMeasure.l2_cauchy_schwarz_grad` (the gradient-specific theorem)
- `Submission/Commons/Analysis/GaussianMeasure/mollified_infDist.lean`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.analyticAt_gaussTransform`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.contDiff_top_gauss_smoothing`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.continuous_gaussML`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.gaussCoeff`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.gaussCoeff_apply_diag`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.gaussCoeff_term_le`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.gaussML`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.gaussML_apply`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.gaussML_diag`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.gaussTransform`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.gauss_moment_le`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.hasFPowerSeriesOnBall_gaussTransform`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.hasSum_gaussCoeff`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.integrable_gaussCoeff_integrand`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.integrable_norm_mul_gauss`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.integral_norm_gaussCoeff_integrand_le`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.norm_gaussCoeff_integrand_le`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.norm_gaussCoeff_le`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.norm_gaussML_le`
  - `Commons.Analysis.GaussianMeasure.MollifierAux.norm_innerSL`
  - `Commons.Analysis.GaussianMeasure.mollified_infDist`
- `Submission/Commons/Analysis/GaussianMeasure/ou_hermite_eigenfunction.lean`
  - `Commons.Analysis.GaussianMeasure.ou_hermite_eigenfunction`
- `Submission/Commons/Analysis/GaussianMeasure/ou_multivariate_hermite_eigenfunction.lean`
  - `Commons.Analysis.GaussianMeasure.exp_neg_norm_eq_prod`
  - `Commons.Analysis.GaussianMeasure.integrand_eq_prod`
  - `Commons.Analysis.GaussianMeasure.inv_sqrt_pow_eq`
  - `Commons.Analysis.GaussianMeasure.ou_multivariate_hermite_eigenfunction`
- `Submission/Commons/Analysis/GaussianMeasure/ou_semigroup_contDiff_bounded.lean`
  - `Commons.Analysis.GaussianMeasure.abs_smoothed_le`
  - `Commons.Analysis.GaussianMeasure.contDiff_gaussKernel`
  - `Commons.Analysis.GaussianMeasure.continuous_smoothed`
  - `Commons.Analysis.GaussianMeasure.gaussKernel`
  - `Commons.Analysis.GaussianMeasure.hasDerivAt_smoothed`
  - `Commons.Analysis.GaussianMeasure.integrable_iteratedDeriv_gaussKernel`
  - `Commons.Analysis.GaussianMeasure.integrable_mul_comp_sub`
  - `Commons.Analysis.GaussianMeasure.integrable_uncurry_prod`
  - `Commons.Analysis.GaussianMeasure.iteratedDeriv_gaussKernel`
  - `Commons.Analysis.GaussianMeasure.ou_semigroup_contDiff_bounded`
  - `Commons.Analysis.GaussianMeasure.ou_substitution`
  - `Commons.Analysis.GaussianMeasure.smoothed_apply`
  - `Commons.Analysis.GaussianMeasure.smoothed_contDiff`
  - `Commons.Analysis.GaussianMeasure.smoothed_lipschitz`
  - `Commons.Analysis.GaussianMeasure.smoothed_sub_eq`
  - `Commons.Analysis.GaussianMeasure.smoothed`
- `Submission/Commons/Analysis/GaussianMeasure/weighted_ibp_grad_inner.lean`
  - `Commons.Analysis.GaussianMeasure.integral_laplacian_mul_eq_neg_inner`
  - `Commons.Analysis.GaussianMeasure.poly_add_le`
- `Submission/Commons/Analysis/InnerProductSpace/exteriorPower_norm_wedge_le_prod.lean`
  - `Commons.Analysis.InnerProductSpace.Hadamard.det_le_prod_diag_of_posSemidef`
  - `Commons.Analysis.InnerProductSpace.Hadamard.det_reindex_e`
  - `Commons.Analysis.InnerProductSpace.Hadamard.finSuccSumPUnit_succ`
  - `Commons.Analysis.InnerProductSpace.Hadamard.finSuccSumPUnit_symm_inl`
  - `Commons.Analysis.InnerProductSpace.Hadamard.finSuccSumPUnit_symm_inr`
  - `Commons.Analysis.InnerProductSpace.Hadamard.finSuccSumPUnit_zero`
  - `Commons.Analysis.InnerProductSpace.Hadamard.finSuccSumPUnit`
  - `Commons.Analysis.InnerProductSpace.Hadamard.fromBlocks_of_reindex`
  - `Commons.Analysis.InnerProductSpace.Hadamard.isHermitian_symm`
  - `Commons.Analysis.InnerProductSpace.Hadamard.posDef_det_le_prod_diag`
  - `Commons.Analysis.InnerProductSpace.exteriorPower_norm_wedge_le_prod`
- `Submission/Commons/Analysis/InnerProductSpace/norm_iMulti_orthonormal.lean`
  - `Commons.Analysis.InnerProductSpace.norm_iMulti_orthonormal`
- `Submission/Commons/Analysis/InnerProductSpace/schur_block_energy3.lean`
  - `Commons.Analysis.InnerProductSpace.schur_block_energy3`
- `Submission/Commons/Analysis/InnerProductSpace/weighted_cauchy_schwarz.lean`
  - `Commons.Analysis.InnerProductSpace.weighted_cauchy_schwarz`
- `Submission/Commons/Analysis/MeasureTheory/lintegral_ofReal_le_of_tendsto_of_nonneg.lean`
  - `Commons.Analysis.MeasureTheory.lintegral_ofReal_le_of_tendsto_of_nonneg`
- `Submission/Commons/Analysis/Polynomial/bernstein_deriv_sqrt_le.lean`
  - `Commons.Analysis.Polynomial.BernsteinAux.exp_theta_zpow`
  - `Commons.Analysis.Polynomial.BernsteinAux.normSq_pow`
  - `Commons.Analysis.Polynomial.BernsteinAux.zeta_zpow_ne_zero`
- `Submission/Commons/Analysis/Sobolev/integral_heatKernel_conv_mul_self.lean`
  - `Commons.Analysis.Sobolev.integrable_heatKernel`
  - `Commons.Analysis.Sobolev.integrable_mul_mul_add_of_integrable`
  - `Commons.Analysis.Sobolev.integrable_mul_shift_mul_of_integrable`
  - `Commons.Analysis.Sobolev.integrable_of_locallyIntegrable_hasCompactSupport`
  - `Commons.Analysis.Sobolev.integral_convolution_selfAdjoint`
  - `Commons.Analysis.Sobolev.integral_heatKernel_conv_mul_self`
- `Submission/Commons/Geometry/Convex/John/john_ellipsoid.lean`
  - `Commons.Geometry.Convex.John.IsInscribed`
  - `Commons.Geometry.Convex.John.centrePoint`
  - `Commons.Geometry.Convex.John.contactData`
  - `Commons.Geometry.Convex.John.contactData_apply`
  - `Commons.Geometry.Convex.John.continuous_pairing_self`
  - `Commons.Geometry.Convex.John.exists_certificate`
  - `Commons.Geometry.Convex.John.exists_max_det`
  - `Commons.Geometry.Convex.John.frob_smul_one`
  - `Commons.Geometry.Convex.John.frob_sub_left`
  - `Commons.Geometry.Convex.John.john_core`
  - `Commons.Geometry.Convex.John.john_ellipsoid`
  - `Commons.Geometry.Convex.John.john_ellipsoid_core`
  - `Commons.Geometry.Convex.John.pairing`
  - `Commons.Geometry.Convex.John.pairing_add_left`
  - `Commons.Geometry.Convex.John.pairing_add_right`
  - `Commons.Geometry.Convex.John.pairing_comm`
  - `Commons.Geometry.Convex.John.pairing_quad`
  - `Commons.Geometry.Convex.John.pairing_self_eq_zero`
  - `Commons.Geometry.Convex.John.pairing_self_nonneg`
  - `Commons.Geometry.Convex.John.pairing_smul_left`
  - `Commons.Geometry.Convex.John.pairing_smul_right`
- `Submission/Commons/Geometry/Convex/convexHull_eq_image_simplex.lean`
  - `Commons.Geometry.Convex.convexHull_eq_image_simplex`
- `Submission/Commons/Geometry/Convex/john_frame.lean`
  - `Commons.Geometry.Convex.john_frame`
- `Submission/Commons/Geometry/Convex/smul_mem_iff_le_inv_gauge.lean`
  - `Commons.Geometry.Convex.smul_mem_iff_le_inv_gauge`
- `Submission/Commons/GeometryOfNumbers/gauge_le_iff.lean`
  - `Commons.GeometryOfNumbers.gauge_le_iff`
- `Submission/Commons/GeometryOfNumbers/urysohn_inequality.lean`
  - `Commons.GeometryOfNumbers.integrable_dir_supp`
  - `Commons.GeometryOfNumbers.integral_dir_supp`
  - `Commons.GeometryOfNumbers.integral_gauss_radial`
  - `Commons.GeometryOfNumbers.supp_ball`
  - `Commons.GeometryOfNumbers.supp_dir`
  - `Commons.GeometryOfNumbers.urysohn_inequality`
- `Submission/Commons/GeometryOfNumbers/volume_real_eq_integral_radial.lean`
  - `Commons.GeometryOfNumbers.ray_slice_eq_Icc`
  - `Commons.GeometryOfNumbers.volume_real_eq_integral_radial`
- `Submission/Commons/GroupTheory/Hopfian/finite_addSubgroups_of_index_le.lean`
  - `Commons.GroupTheory.Hopfian.factorial_smul_mem_of_index_le`
  - `Commons.GroupTheory.Hopfian.finite_addSubgroups_containing`
  - `Commons.GroupTheory.Hopfian.finite_addSubgroups_of_finite`
  - `Commons.GroupTheory.Hopfian.finite_addSubgroups_of_index_le`
  - `Commons.GroupTheory.Hopfian.finite_quotient_of_finiteIndex'`
- `Submission/Commons/Lattice/Counting/card_inter_closedBall_tendsto.lean`
  - `Commons.Lattice.Counting.card_inter_closedBall_tendsto`
  - `Commons.Lattice.Counting.lattice_ball_card_eq_smulSet`
- `Submission/Commons/Lattice/Counting/finite_pure_sublattices_gram.lean`
  - `Commons.Lattice.Counting.toQMap_apply`
  - `Commons.Lattice.Counting.toQMap_injective`
  - `Commons.Lattice.Counting.toQMap`
- `Submission/Commons/Lattice/Counting/finite_sublattices_int_count.lean`
  - `Commons.Lattice.Counting.gramReal_diag_scale`
  - `Commons.Lattice.Counting.map_transpose_int_real`
  - `Commons.Lattice.Counting.nat_prod_ge_factor`
  - `Commons.Lattice.Counting.witness_full_minor`
- `Submission/Commons/Lattice/Minkowski/ball_packing.lean`
  - `Commons.Lattice.Minkowski.measure_biUnion_ball_pairwise`
  - `Commons.Lattice.Minkowski.volume_real_biUnion_ball_lattice`
- `Submission/Commons/Lattice/Minkowski/bounded_basis_covolume_one.lean`
  - `Commons.Lattice.Minkowski.RealBasis`
  - `Commons.Lattice.Minkowski.RealBasis_apply`
  - `Commons.Lattice.Minkowski.coord_zero_outside`
  - `Commons.Lattice.Minkowski.lambda1_ge_one`
  - `Commons.Lattice.Minkowski.mem_of_proj_orth_eq_zero'`
  - `Commons.Lattice.Minkowski.proj_orth_eq_zero_of_mem'`
  - `Commons.Lattice.Minkowski.repr_prefix_zero`
  - `Commons.Lattice.Minkowski.roundNear`
  - `Commons.Lattice.Minkowski.roundNear_dist`
  - `Commons.Lattice.Minkowski.roundz`
  - `Commons.Lattice.Minkowski.roundz_dist`
  - `Commons.Lattice.Minkowski.roundz_zero`
- `Submission/Commons/Lattice/Minkowski/bounded_basis_of_bounded_realizers.lean`
  - `Commons.Lattice.Minkowski.bbbr.finrank_lattice_euclid`
  - `Commons.Lattice.Minkowski.bbbr.mem_of_proj_orth_eq_zero'`
  - `Commons.Lattice.Minkowski.bbbr.repr_last_eq_zero_of_mem_prefixSpan`
  - `Commons.Lattice.Minkowski.bbbr.roundz_zero`
- `Submission/Commons/Lattice/Minkowski/closedBall_packing.lean`
  - `Commons.Lattice.Minkowski.E`
  - `Commons.Lattice.Minkowski.volume_real_biUnion_closedBall_lattice`
  - `Commons.Lattice.Minkowski.volume_real_biUnion_closedBall_pairwise`
- `Submission/Commons/Lattice/Minkowski/covol_span_wedge.lean`
  - `Commons.Lattice.Minkowski.Euclid`
  - `Commons.Lattice.Minkowski.covol_span_wedge`
  - `Commons.Lattice.Minkowski.measureReal_fundamentalDomain_std`
  - `Commons.Lattice.Minkowski.real_expansion`
  - `Commons.Lattice.Minkowski.span_top_of_linearIndependent`
  - `Commons.Lattice.Minkowski.stdOrth`
- `Submission/Commons/Lattice/Minkowski/covolume_eq_of_eq.lean`
  - `Commons.Lattice.Minkowski.covolume_eq_of_eq`
- `Submission/Commons/Lattice/Minkowski/covolume_le_covolume_of_le.lean`
  - `Commons.Lattice.Minkowski.covolume_le_covolume_of_le`
- `Submission/Commons/Lattice/Minkowski/flag_basis.lean`
  - `Commons.Lattice.Minkowski.flagBasis.Q_le_W_restrict`
- `Submission/Commons/Lattice/Minkowski/lower_product_bound.lean`
  - `Commons.Lattice.Minkowski.fin_prod_add_le_add`
  - `Commons.Lattice.Minkowski.lower_product_bound`
- `Submission/Commons/Lattice/Minkowski/minkowski_second_upper.lean`
  - `Commons.Lattice.Minkowski.PreSet`
  - `Commons.Lattice.Minkowski.interior_exclusion`
  - `Commons.Lattice.Minkowski.li_int_of_li_real`
- `Submission/Commons/Lattice/Module/basis_extension_pure.lean`
  - `Commons.Lattice.Module.BasisExtensionPure.ambient_mem_of_zsmul_mem`
  - `Commons.Lattice.Module.BasisExtensionPure.comap_pure`
  - `Commons.Lattice.Module.BasisExtensionPure.leMap`
  - `Commons.Lattice.Module.BasisExtensionPure.leMap_apply_val`
  - `Commons.Lattice.Module.BasisExtensionPure.leMap_ker`
  - `Commons.Lattice.Module.E`
  - `Commons.Lattice.Module.basis_extension_pure`
- `Submission/Commons/Lattice/PoissonSummation/lattice_psf.lean`
  - `Commons.Lattice.PoissonSummation.IntZ_add`
  - `Commons.Lattice.PoissonSummation.IntZ_zero`
  - `Commons.Lattice.PoissonSummation.Ld_eq_span_dualVec`
  - `Commons.Lattice.PoissonSummation.dualComb_mem`
- `Submission/Commons/Lattice/PoissonSummation/lattice_shifted_mass_le_rank.lean`
  - `Commons.Lattice.PoissonSummation.lsmLift_coordMatrix_apply`
- `Submission/Commons/Lattice/SuccessiveMinima/Basic.lean`
  - `Commons.Lattice.SuccessiveMinima.exists_linearIndependent_of_successiveMinimum_lt`
  - `Commons.Lattice.SuccessiveMinima.successiveMinimumSet_nonempty_of_exists_linearIndependent`
- `Submission/Commons/Lattice/SuccessiveMinima/realisation_linearIndependent.lean`
  - `Commons.Lattice.SuccessiveMinima.exists_linearIndependent_of_successiveMinimum`
- `Submission/Commons/LinearAlgebra/ExteriorPower/iMulti_det_smul.lean`
  - `Commons.LinearAlgebra.ExteriorPower.alternatingMap_det_smul`
  - `Commons.LinearAlgebra.ExteriorPower.alternatingMap_sum_functions`
  - `Commons.LinearAlgebra.ExteriorPower.alternatingMap_sum_perm`
  - `Commons.LinearAlgebra.ExteriorPower.det_smul_final`
  - `Commons.LinearAlgebra.ExteriorPower.iMulti_det_smul`
  - `Commons.LinearAlgebra.ExteriorPower.smul_sign_smul`
  - `Commons.LinearAlgebra.ExteriorPower.sum_univ_eq_sum_subtype`
- `Submission/Commons/LinearAlgebra/Matrix/det_gram_mul_relative_lower.lean`
  - `Commons.LinearAlgebra.Matrix.det_gram_mul_relative_lower`
- `Submission/Commons/LinearAlgebra/Matrix/exists_det_ne_zero_of_rank_ge.lean`
  - `Commons.LinearAlgebra.Matrix.exists_det_ne_zero_of_rank_ge`
- `Submission/Commons/LinearAlgebra/Matrix/exists_submatrix_det_ne_zero_of_cols_linearIndependent.lean`
  - `Commons.LinearAlgebra.Matrix.qprod_erase_mul`
  - `Commons.LinearAlgebra.Matrix.zq_scaled`
- `Submission/Commons/LinearAlgebra/Matrix/posDef_dotProduct_le_trace_mul_inv_dot.lean`
  - `Commons.LinearAlgebra.Matrix.sum_sq_le_sum_pos_mul_sum_div`
- `Submission/Commons/Measure/Integral/integrable_exp_neg_mul_sq_norm_scaled.lean`
  - `Commons.Measure.Integral.integrable_exp_neg_mul_sq_norm_aux`
  - `Commons.Measure.Integral.integrable_exp_neg_mul_sq_norm_scaled`
- `Submission/Commons/Measure/Integral/integral_smoothing_rpow_le_of_integrable.lean`
  - `Commons.Measure.Integral.continuous_kernel_left`
  - `Commons.Measure.Integral.continuous_kernel_pair`
  - `Commons.Measure.Integral.continuous_kernel_right`
  - `Commons.Measure.Integral.integrable_one_add_norm_div_pow`
  - `Commons.Measure.Integral.integral_one_add_norm_div_pow`
  - `Commons.Measure.Integral.integral_smoothing_rpow_le_of_integrable`
  - `Commons.Measure.Integral.ofReal_integral_le_lintegral`
  - `Commons.Measure.Integral.one_add_div_rpow_neg`
  - `Commons.Measure.Integral.rpow_s_mul_inv_pow`
  - `Commons.Measure.Integral.weight_rpow_le_smoothing`
- `Submission/Commons/Measure/Mollification/tendsto_pairing_mollMeasure.lean`
  - `Commons.Measure.Mollification.eventually_dist_convolution_le`
  - `Commons.Measure.Mollification.tendsto_pairing_mollMeasure`
- `Submission/Cvp.lean`
  - `Submission.Cvp.det_quot_rank_one`
  - `Submission.Cvp.image_pieces_ae_voronoi`
  - `Submission.Cvp.mem_productBody_iff`
  - `Submission.Cvp.monotone_voronoi_wins`
  - `Submission.Cvp.openCell_measurableSet`
  - `Submission.Cvp.productBody`
  - `Submission.Cvp.productBody_add_mem`
  - `Submission.Cvp.psi_eq_on_piece`
  - `Submission.Cvp.psi_mem_voronoi`
  - `Submission.Cvp.quotLattice_subset_orthogonal`
  - `Submission.Cvp.volume_interior_eq_volume_voronoi`
  - `Submission.Cvp.volume_psiCan_image`
  - `Submission.Cvp.volume_psiCan_image_piece'`
  - `Submission.Cvp.volume_psiCan_image_tsum_pieces`
- `Submission/DetQuot.lean`
  - `Submission.DetQuot.determinant_quot`
  - `Submission.DetQuot.gram_det_head_tail`
  - `Submission.DetQuot.head_span_eq`
- `Submission/EpsVoronoi.lean`
  - `Submission.EpsVoronoi.ball_subset_image_ball`
  - `Submission.EpsVoronoi.bernoulli_lower`
  - `Submission.EpsVoronoi.cell_subset_image_add_ball`
  - `Submission.EpsVoronoi.cell_subset_image_scale`
  - `Submission.EpsVoronoi.coord_e_j`
  - `Submission.EpsVoronoi.det_one_add_close`
  - `Submission.EpsVoronoi.diag_prod_one_close`
  - `Submission.EpsVoronoi.diag_prod_sandwich`
  - `Submission.EpsVoronoi.e_j`
  - `Submission.EpsVoronoi.halfspace_for_cell`
  - `Submission.EpsVoronoi.inner_dev_abs_le`
  - `Submission.EpsVoronoi.measureReal_map_cell`
  - `Submission.EpsVoronoi.measure_cell_sandwich`
  - `Submission.EpsVoronoi.mvec_entry_le`
  - `Submission.EpsVoronoi.norm_e_j`
  - `Submission.EpsVoronoi.norm_upper_image`
  - `Submission.EpsVoronoi.perm_term_bound`
  - `Submission.EpsVoronoi.scale_mem_voronoi_cell`
  - `Submission.EpsVoronoi.scale_two_le`
  - `Submission.EpsVoronoi.sign_smul_abs`
  - `Submission.EpsVoronoi.stable_image_cell_eps`
  - `Submission.EpsVoronoi.voronoiImage_sandwich`
  - `Submission.EpsVoronoi.voronoiImage_subset_scale`
- `Submission/Filtration.lean`
  - `Submission.Filtration.smulLattice_le_of_le_smul`
  - `Submission.Filtration.stable_bot`
  - `Submission.Filtration.vertex_minimizers_nested`
  - `Submission.Filtration.vtxChain_le`
  - `Submission.Filtration.vtxMinimizer_zero`
- `Submission/Fix/HermiteSumDenseL2.lean`
  - `Commons.Analysis.GaussianMeasure.coeFn_finset_sum`
- `Submission/Fix/MemLpGaugeHermiteSum.lean`
  - `Commons.Analysis.GaussianMeasure.exists_gauge_comparable_norm`
  - `Commons.Analysis.GaussianMeasure.exists_norm_le_gauge`
- `Submission/FundBody.lean`
  - `Submission.FundBody.interior_sum_component₁`
- `Submission/GaugeNormed.lean`
  - `Submission.GaugeNormed.GSp.balanced_of_symmetric`
  - `Submission.GaugeNormed.GSp.core`
  - `Submission.GaugeNormed.GSp.instAddCommGroup`
  - `Submission.GaugeNormed.GSp.instModuleReal`
  - `Submission.GaugeNormed.GSp.instNorm`
  - `Submission.GaugeNormed.GSp.norm_def`
  - `Submission.GaugeNormed.GSp.normedAddCommGroup`
  - `Submission.GaugeNormed.GSp`
- `Submission/GaussianChaos.lean`
  - `Submission.GaussianChaos.energy_ne_zero`
  - `Submission.GaussianChaos.hermSum_apply`
  - `Submission.GaussianChaos.integrable_herm_mul`
  - `Submission.GaussianChaos.integral_sq_finset_sum`
- `Submission/GaussianMeasure.lean`
  - `Submission.GaussianMeasure.integral_exp_neg_b_mul_sq_norm`
- `Submission/IsotropicMass.lean`
  - `Submission.IsotropicMass.mvec_image_smul`
- `Submission/KConvex.lean`
  - `Submission.KConvex.continuous_herm`
- `Submission/KConvexL2.lean`
  - `Submission.KConvexL2.exists_norm_le_mul_gauge`
- `Submission/LEllStar.lean`
  - `Submission.LEllStar.frobSq_nonneg`
  - `Submission.LEllStar.frobSq`
  - `Submission.LEllStar.gaussZ_zero`
  - `Submission.LEllStar.integral_norm_sq_act`
  - `Submission.LEllStar.toLpLin_add_apply`
  - `Submission.LEllStar.toLpLin_zero_apply`
- `Submission/LatticeBasics.lean`
  - `Submission.LatticeBasics.det_ge_one_of_all_subdet`
- `Submission/LatticeParam.lean`
  - `Submission.LatticeParam.basisChange`
  - `Submission.LatticeParam.basisChange_det_eq_one_or_neg_one`
  - `Submission.LatticeParam.basisChange_mul_inv`
  - `Submission.LatticeParam.basisChange_smul_eq`
  - `Submission.LatticeParam.basisMatrix_col`
  - `Submission.LatticeParam.basisMatrix_mul_basisChange`
  - `Submission.LatticeParam.coord`
- `Submission/MainStable.lean`
  - `Submission.MainStable.boosted_factor_bound`
- `Submission/Poisson.lean`
  - `Submission.Poisson.covolume_eq_abs_det_change`
  - `Submission.Poisson.shifted_mass_le`
  - `Submission.Poisson.volume_fundamentalDomain_orthonormal`
  - `Submission.Poisson.volume_fundamentalDomain_orthonormal'`
  - `Submission.Poisson.volume_unitCube_EuclideanSpace`
  - `Submission.Poisson.volume_unitCube_pi`
  - `Submission.Poisson.zero_mem_dual`
- `Submission/QuotientLattice.lean`
  - `Submission.QuotientLattice.DisjointPair`
  - `Submission.QuotientLattice.adapted_span_tail`
  - `Submission.QuotientLattice.disjoint_of_orthogonal`
  - `Submission.QuotientLattice.exists_adapted_basis`
  - `Submission.QuotientLattice.exists_adapted_basis_span`
  - `Submission.QuotientLattice.exists_adapted_quotBasis`
  - `Submission.QuotientLattice.gaussian_tsum_iso`
  - `Submission.QuotientLattice.gaussian_tsum_iso_shift`
  - `Submission.QuotientLattice.isoLatticeEquiv`
  - `Submission.QuotientLattice.ker_quotHom`
  - `Submission.QuotientLattice.linIndep_basis_values`
  - `Submission.QuotientLattice.linIndep_reindexed`
  - `Submission.QuotientLattice.mass_le_of_norm_decreasing`
  - `Submission.QuotientLattice.mass_sup_le_sup_smul`
  - `Submission.QuotientLattice.mass_sup_mul`
  - `Submission.QuotientLattice.norm_sq_orthogonal_ambient`
  - `Submission.QuotientLattice.quotBasis_of_adapted`
  - `Submission.QuotientLattice.quotHom`
  - `Submission.QuotientLattice.quotLattice_eq_span_proj`
  - `Submission.QuotientLattice.quotLattice_eq_span_tail`
  - `Submission.QuotientLattice.sumEquiv`
  - `Submission.QuotientLattice.sumTo`
  - `Submission.QuotientLattice.sumTo_inj`
  - `Submission.QuotientLattice.sumTo_surj`
  - `Submission.QuotientLattice.supAdd_injE`
  - `Submission.QuotientLattice.tail_values_linIndep_Z`
  - `Submission.QuotientLattice.tsum_iso_reindex`
- `Submission/RhoBasics.lean`
  - `Submission.RhoBasics.rho_term_nonneg`
- `Submission/SameGrad.lean`
  - `Submission.SameGrad.bad_set_volume_lin`
  - `Submission.SameGrad.cell_integral_difference_le_matrix`
  - `Submission.SameGrad.cell_integral_difference_le_sq`
  - `Submission.SameGrad.fGauss_apply`
  - `Submission.SameGrad.f_norm_sq_eq_f_dist_sq_on_cell`
  - `Submission.SameGrad.image_vadd`
  - `Submission.SameGrad.shapeG_curve_hasDerivAt`
  - `Submission.SameGrad.shapeG_curve_hasDerivAt_trace`
  - `Submission.SameGrad.shapeH_sub_shapeG_hasDerivAt_zero`
  - `Submission.SameGrad.shapeH_sub_shapeG_isBigO`
- `Submission/ShapeDeriv.lean`
  - `Submission.ShapeDeriv.gammaMass_comp_linearMap`
  - `Submission.ShapeDeriv.mvec_one_add_lipschitz_opNorm`
  - `Submission.ShapeDeriv.scaled_image_eq`
  - `Submission.ShapeDeriv.sum_abs_le_of_entry`
- `Submission/StableClosure.lean`
  - `Submission.StableClosure.colSum_norm_ge_one_of_limit`
  - `Submission.StableClosure.colSum_norm_ge_one_of_stable_sequence`
- `Submission/StableCompact.lean`
  - `Submission.StableCompact.matrixOfCols`
  - `Submission.StableCompact.matrixOfCols_cols`
  - `Submission.StableCompact.stable_lattices_in_compact_set`
- `Submission/StableLattices.lean`
  - `Submission.StableLattices.rho_le_three_halves_of_stable_gamma`
  - `Submission.StableLattices.t_pos_nat`
  - `Submission.StableLattices.voronoi_measurable_stable`
- `Submission/StableOpen.lean`
  - `Submission.StableOpen.sqrt_det_gram_relative_lower`
- `Submission/StablePrecompact.lean`
  - `Submission.StablePrecompact.stable_voronoi_cells_in_common_ball`
  - `Submission.StablePrecompact.stable_voronoi_uniform_bounded`
- `Submission/TFacts.lean`
  - `Submission.TFacts.inv_t_le_inv_twenty`
  - `Submission.TFacts.log_le_log_of_le`
  - `Submission.TFacts.t_mono`
- `Submission/TailBounds.lean`
  - `Submission.exp_neg_1200_le`
  - `Submission.exp_neg_le_of_ge`
  - `Submission.gauss_tail_le_geom`
  - `Submission.gauss_tail_le_quarter_of_ge`
  - `Submission.gauss_tail_le_two_exp_neg`
- `Submission/Transport.lean`
  - `Submission.Transport.det_pushforward`
  - `Submission.Transport.pushforward_discrete`
  - `Submission.Transport.stable_transported_iff`
  - `Submission.Transport.stable_transported_of_stable`
- `Submission/Uncrossing.lean`
  - `Submission.Uncrossing.projMap_apply`
  - `Submission.Uncrossing.realSpan_sup`
  - `Submission.Uncrossing.span_inter_eq_span_inf`
- `Submission/VoronoiContinuity.lean`
  - `Submission.VoronoiContinuity.boundary_subset_tieSet`
  - `Submission.VoronoiContinuity.cell_mem_iff_interior_of_not_tie`
  - `Submission.VoronoiContinuity.interior_mem_not_tieSet`
  - `Submission.VoronoiContinuity.strict_violation_of_not_mem_cell_of_not_tie`
  - `Submission.VoronoiContinuity.voronoi_eq_on_ball_of_fragment_eq`
- `Submission/VoronoiMeasure.lean`
  - `Submission.VoronoiMeasure.nearest_of_vadd_mem`

One additional source declaration became unused after the Gaussian mass
monotonicity proof stopped requiring measure hypotheses.

- `Submission/Concentration.lean`
  - `Submission.Concentration.closed_neighborhood_thickening`

### Duplicate declarations consolidated

| Removed declaration | Original source file | Declaration that carries the result |
| --- | --- | --- |
| `Commons.Analysis.GaussianMeasure.BCD.exists_weakGradient_of_memSobolev_one` | `Submission/BConjDiagonal.lean` | `Commons.Analysis.Sobolev.weakGradient_of_memSobolev_one` |
| `Commons.Analysis.GaussianMeasure.gaussian_isoperimetric_via_ehrhard` | `Submission/GaussIsoperimetricViaEhrhard.lean` | `Commons.Analysis.GaussianMeasure.gaussian_isoperimetric_blowup` |
| `Commons.Analysis.GaussianMeasure.grad_add'` | `Submission/Commons/Analysis/GaussianMeasure/brascamp_lieb_truncated.lean` | `Commons.Analysis.GaussianMeasure.grad_add` |
| `Commons.Lattice.Counting.finite_sublattices_int_count` | `Submission/Commons/Lattice/Counting/finite_sublattices_int_count.lean` | `Commons.Lattice.Counting.finite_sublattices_int` |
| `Submission.Uncrossing.uncrossing_rank` | `Submission/Uncrossing.lean` | `Commons.Lattice.Finrank.finrank_sup_add_finrank_inf_eq_of_discrete` |
| `Commons.Analysis.GaussianMeasure.creation_energy_aux` (private) | `Submission/Commons/Analysis/GaussianMeasure/creation_energy_bound_even_smooth.lean` | `Commons.Analysis.GaussianMeasure.creation_energy_bound_even_smooth` |
| `Commons.Analysis.Fourier.ft_norm_sq_E` | `Submission/Commons/Analysis/Fourier/gaussian_psf_core.lean` | `EuclideanSpace.real_norm_sq_eq` |
| `Commons.Analysis.GaussianMeasure.nrm_sq` (private) | `Submission/Commons/Analysis/GaussianMeasure/ball_mass_ge_cdf_sub.lean` | `EuclideanSpace.real_norm_sq_eq` |
| `Commons.Analysis.GaussianMeasure.integral_exp_pi_sq` (private) | `Submission/Commons/Analysis/GaussianMeasure/ehrhard_inequality_one_convex.lean` | `Commons.Analysis.GaussianMeasure.integral_gauss` |
| `Commons.Analysis.GaussianMeasure.gaussian_mass_one` (private) | `Submission/Commons/Analysis/GaussianMeasure/second_moment_diagonal.lean` | `Commons.Analysis.GaussianMeasure.gaussian_total_mass_one` |
| `Commons.GeometryOfNumbers.integrable_norm_sq_exp_pi` | `Submission/Commons/GeometryOfNumbers/minkowski_polar_lower.lean` | `Commons.Measure.Integral.integrable_norm_sq_mul_exp_neg_pi` |
| `Submission.IsotropicMass.integrable_norm_sq_gaussian` | `Submission/IsotropicMass.lean` | `Commons.Measure.Integral.integrable_norm_sq_mul_exp_neg_pi` |
| `Commons.GeometryOfNumbers.norm_coe_sphere` | `Submission/Commons/GeometryOfNumbers/urysohn_inequality.lean` | `Commons.GeometryOfNumbers.norm_coe_sphere_one` |
| `Commons.Analysis.Asymptotics.integrable_exp_neg_mul_sq_norm` (private) | `Submission/Commons/Analysis/Asymptotics/integrable_pow_mul_exp_neg_sq.lean` | `Commons.Measure.Integral.integrable_rexp_neg_mul_sq_norm` |
| `Commons.Analysis.GaussianMeasure.integrable_gaussian` (private) | `Submission/Commons/Analysis/GaussianMeasure/ball_mass_ge_cdf_sub.lean` | `Commons.Measure.Integral.integrable_rexp_neg_mul_sq_norm` |
| `Submission.GaussianMeasure.gaussian_density_integrable` | `Submission/GaussianMeasure.lean` | `Commons.Measure.Integral.integrable_rexp_neg_mul_sq_norm` |
| `Commons.LinearAlgebra.Matrix.rat_linIndep_of_int` (private) | `Submission/Commons/LinearAlgebra/Matrix/exists_submatrix_det_ne_zero_of_cols_linearIndependent.lean` | `Commons.LinearAlgebra.Matrix.linearIndependent_rat_of_int` |
| `Commons.Analysis.Asymptotics.exp_rpow` (private) | `Submission/Commons/Analysis/Asymptotics/growth_fderiv2_logLaplace.lean` | `Commons.Analysis.Convex.exp_rpow` |
| `Commons.Analysis.GaussianMeasure.Phi` (private) | `Submission/Commons/Analysis/GaussianMeasure/ehrhard_inequality_one_convex.lean` | `Commons.Analysis.GaussianMeasure.gPhi` |
| `Commons.Analysis.GaussianMeasure.phi_pos` (private) | `Submission/Commons/Analysis/GaussianMeasure/ehrhard_inequality_one_convex.lean` | `Commons.Analysis.GaussianMeasure.gPhi_pos` |
| `Commons.Analysis.GaussianMeasure.phi_le_one` (private) | `Submission/Commons/Analysis/GaussianMeasure/ehrhard_inequality_one_convex.lean` | `Commons.Analysis.GaussianMeasure.gPhi_lt_one` by weakening |
| `Commons.Analysis.GaussianMeasure.hermR` (private) | `Submission/Commons/Analysis/GaussianMeasure/integral_mul_mvpoly_eq_zero_of_hermite.lean` | `Commons.Analysis.GaussianMeasure.hermR` in `hermite_multivariate_span.lean` |
| `Commons.Analysis.GaussianMeasure.aeval_hermR_real` (private) | `Submission/Commons/Analysis/GaussianMeasure/integral_mul_mvpoly_eq_zero_of_hermite.lean` | `Commons.Analysis.GaussianMeasure.aeval_hermR_real` in `hermite_multivariate_span.lean` |
| `Commons.Analysis.GaussianMeasure.eval_aeval_X_real` (private) | `Submission/Commons/Analysis/GaussianMeasure/integral_mul_mvpoly_eq_zero_of_hermite.lean` | `Commons.Analysis.GaussianMeasure.eval_aeval_X` |
| `Commons.Analysis.GaussianMeasure.cdf` (private) | `Submission/GaussIsoperimetricViaEhrhard.lean` | `Commons.Analysis.GaussianMeasure.gPhi` |
| `Commons.Analysis.GaussianMeasure.cdf_continuous` (private) | `Submission/GaussIsoperimetricViaEhrhard.lean` | `Commons.Analysis.GaussianMeasure.gPhi_continuous` |
| `Commons.Analysis.GaussianMeasure.cdf_eq_add` (private) | `Submission/GaussIsoperimetricViaEhrhard.lean` | Its sole use proved continuity, which uses `Commons.Analysis.GaussianMeasure.gPhi_continuous`. |
| `Commons.Analysis.GaussianMeasure.cdf_strictMono` (private) | `Submission/GaussIsoperimetricViaEhrhard.lean` | `Commons.Analysis.GaussianMeasure.gPhi_strictMono` |
| `Commons.Analysis.GaussianMeasure.sq_int_mul_le_sq_mul` (private) | `Submission/Commons/Analysis/GaussianMeasure/mehler_operator_contraction_l2.lean` | `Commons.Analysis.GaussianMeasure.sq_integral_mul_le_integral_sq_mul_meas` |
| `Commons.Analysis.GaussianMeasure.sq_int_mul_le_sq_mul` (private) | `Submission/Fix/IntegrableMehlerSq.lean` | `Commons.Analysis.GaussianMeasure.sq_integral_mul_le_integral_sq_mul_meas` |
| `Commons.Analysis.GaussianMeasure.eval_aeval_X_herm` (private) | `Submission/HermiteProductMemLp.lean` | The caller uses `Polynomial.aeval_algHom_apply` and `MvPolynomial.aeval_X`; `Commons.Analysis.GaussianMeasure.eval_aeval_X` remains. |
| `Submission.LatticeBasics.discreteTopology_of_le` | `Submission/LatticeBasics.lean` | `Commons.Lattice.Discrete.discreteTopology_of_le` |
| `Commons.Analysis.GaussianMeasure.coord_smul` (private) | `Submission/Commons/Analysis/GaussianMeasure/creation_energy_bound_even_smooth.lean` | The caller uses `PiLp.smul_apply` directly. |
| `Commons.Analysis.GaussianMeasure.coordPair_integrableOn` (private) | `Submission/Commons/Analysis/GaussianMeasure/bobkov_maximum_mass_of_B_conjecture.lean` | The shared `Commons.Measure.Integral.coordPair_integrableOn` follows from `integrable_norm_sq_mul_exp_neg_pi`. |
| `Submission.ShapeDeriv.coordPair_integrableOn` | `Submission/ShapeDeriv.lean` | The shared `Commons.Measure.Integral.coordPair_integrableOn` follows from `integrable_norm_sq_mul_exp_neg_pi`. |
| `Commons.Analysis.GaussianMeasure.coordPair_norm_le` (private) | `Submission/Commons/Analysis/GaussianMeasure/bobkov_maximum_mass_of_B_conjecture.lean` | The shared coordinate-pair theorem uses the norm-square bound. |
| `Submission.ShapeDeriv.coordPair_norm_le` | `Submission/ShapeDeriv.lean` | The shared coordinate-pair theorem uses the norm-square bound. |
| `Commons.Analysis.GaussianMeasure.gaussian_b_integrable` (private) | `Submission/Commons/Analysis/GaussianMeasure/bobkov_maximum_mass_of_B_conjecture.lean` | The callers use `Commons.Measure.Integral.integrable_rexp_neg_mul_sq_norm` directly. |
| `Submission.ShapeDeriv.gaussian_b_integrable` | `Submission/ShapeDeriv.lean` | The callers use `Commons.Measure.Integral.integrable_rexp_neg_mul_sq_norm` directly. |
| `Commons.Analysis.GaussianMeasure.mul_exp_neg_le_one` (private) | `Submission/Commons/Analysis/GaussianMeasure/bobkov_maximum_mass_of_B_conjecture.lean` | The remaining pointwise proof uses `Real.mul_exp_neg_le_exp_neg_one` directly. |
| `Submission.ShapeDeriv.mul_exp_neg_le_one` | `Submission/ShapeDeriv.lean` | The remaining pointwise proof uses `Real.mul_exp_neg_le_exp_neg_one` directly. |
| `Commons.Analysis.GaussianMeasure.norm_sq_exp_full_le` (private) | `Submission/Commons/Analysis/GaussianMeasure/bobkov_maximum_mass_of_B_conjecture.lean` | The shared coordinate-pair theorem uses the integrable Gaussian norm-square envelope. |
| `Submission.ShapeDeriv.norm_sq_exp_full_le` | `Submission/ShapeDeriv.lean` | The shared coordinate-pair theorem uses the integrable Gaussian norm-square envelope. |
| `Commons.Analysis.GaussianMeasure.norm_sq_exp_half` (private) | `Submission/Commons/Analysis/GaussianMeasure/bobkov_maximum_mass_of_B_conjecture.lean` | The shared coordinate-pair theorem uses the integrable Gaussian norm-square envelope. |
| `Submission.ShapeDeriv.norm_sq_exp_half` | `Submission/ShapeDeriv.lean` | The shared coordinate-pair theorem uses the integrable Gaussian norm-square envelope. |
| `Commons.Analysis.Convex.hasSum_exp_series` | `Submission/Commons/Analysis/Convex/contDiff_logLaplace_penalty.lean` | The exponential series in Mathlib with `Real.exp_eq_exp_ℝ` |
| `Commons.Analysis.GaussianMeasure.even_convex_min` (private) | `Submission/Commons/Analysis/GaussianMeasure/creation_energy_bound_even_smooth.lean` | The shared convexity lemma in `convex_sub_quadratic_lower_bound.lean` |
| `Commons.Analysis.GaussianMeasure.pi_mul_norm_sq_add_le` (private) | `Submission/Commons/Analysis/GaussianMeasure/creation_energy_bound_even_smooth.lean` | The shared quadratic lower bound in `convex_sub_quadratic_lower_bound.lean` |
| `Commons.Analysis.GaussianMeasure.poly_mul_le'` (private) | `Submission/Commons/Analysis/GaussianMeasure/creation_energy_bound_even_smooth.lean` | Mathlib's `mul_mul_mul_comm` and `pow_add` at the former call sites |
| `Commons.Analysis.GaussianMeasure.epr_even_convex_min` (private) | `Submission/Commons/Analysis/GaussianMeasure/even_poincare_smooth_of_range_dense.lean` | The shared convexity lemma in `convex_sub_quadratic_lower_bound.lean` |
| `Commons.Analysis.GaussianMeasure.epr_laplacian_eq_sum_fderiv` (private) | `Submission/Commons/Analysis/GaussianMeasure/even_poincare_smooth_of_range_dense.lean` | `Commons.Analysis.GaussianMeasure.laplacian_eq_sum_fderiv` in `weighted_ibp_grad_inner.lean` |
| `Commons.Analysis.GaussianMeasure.epr_pi_mul_norm_sq_add_le` (private) | `Submission/Commons/Analysis/GaussianMeasure/even_poincare_smooth_of_range_dense.lean` | The shared quadratic lower bound in `convex_sub_quadratic_lower_bound.lean` |
| `Commons.Analysis.GaussianMeasure.abs_aeval_hermite_le` (private) | `Submission/Commons/Analysis/GaussianMeasure/mehler_hermite_sum.lean` | The shared Hermite growth proof in `ou_semigroup_contDiff_bounded.lean` |
| `Commons.Analysis.GaussianMeasure.abs_prod_aeval_hermite_le` (private) | `Submission/Commons/Analysis/GaussianMeasure/mehler_hermite_sum.lean` | The shared Hermite-product growth theorem in `ou_semigroup_contDiff_bounded.lean` |
| `Commons.Analysis.GaussianMeasure.poly_mul_le` (private) | `Submission/Commons/Analysis/GaussianMeasure/weighted_ibp_grad_inner.lean` | Mathlib's `mul_mul_mul_comm` and `pow_add` at the former call sites |
| `Commons.Measure.Integral.integral_euclideanSpace_prod_coord_real` (private) | `Submission/Commons/Measure/Integral/gaussian_second_moment_exp_pi.lean` | The original public Fubini theorem in `ou_multivariate_hermite_eigenfunction.lean` |
| `Submission.DetQuot.inner_coord_sum` | `Submission/DetQuot.lean` | `PiLp.inner_apply` |
| `Commons.Analysis.GaussianMeasure.hermN` (private) | `Submission/Fix/HermSumDenseVec.lean` | `Submission.GaussianChaos.herm` in `Submission/HermiteProductMemLp.lean` |
| `Commons.Analysis.GaussianMeasure.inner_eq_sum` (private) | `Submission/Fix/HermiteProductDenseL2.lean` | `PiLp.inner_apply` |
| `Commons.Analysis.GaussianMeasure.hermFun` (private) | `Submission/Fix/HermiteSumDenseL2.lean` | `Submission.GaussianChaos.herm` in `Submission/HermiteProductMemLp.lean` |
| `Commons.Analysis.GaussianMeasure.abs_aeval_hermite_le` (private) | `Submission/Fix/IntegrableMehlerData.lean` | The shared Hermite growth proof in `ou_semigroup_contDiff_bounded.lean` |
| `Commons.Analysis.GaussianMeasure.abs_prod_aeval_hermite_le` (private) | `Submission/Fix/IntegrableMehlerData.lean` | The shared Hermite-product growth theorem in `ou_semigroup_contDiff_bounded.lean` |
| `Submission.ShapeDeriv.inner_coord_sum` | `Submission/ShapeDeriv.lean` | `PiLp.inner_apply` |

### Source declaration made local

The private `Commons.Measure.Integral.gaussQ` in
`Submission/Commons/Measure/Integral/gaussian_second_moment_exp_pi.lean`
became a local `let` in its sole proof.

### Further source removals

The retained copy omits the following 59 additional declarations.
The total is 676 distinct source removals. This count treats moves,
renames and changes in visibility as continuing declarations.

- `Submission/Commons/Analysis/Convolution/aemeasurable_uncurry_ofReal_mul_enorm_sq.lean`
  - `Commons.Analysis.Convolution.aemeasurable_uncurry_ofReal_mul_enorm_sq`
- `Submission/Commons/Analysis/Convolution/enorm_convolution_sub_le.lean`
  - `Commons.Analysis.Convolution.ae_integrable_smul_convolution` (private)
  - `Commons.Analysis.Convolution.ae_lintegral_enorm_mul_enorm_rpow_two_lt_top` (private)
  - `Commons.Analysis.Convolution.enorm_convolution_sub_le`
  - `Commons.Analysis.Convolution.lintegral_enorm_rpow_two_lt_top` (private)
- `Submission/Commons/Analysis/Convolution/tendsto_integral_sq_moll_sub_compact_measurable.lean`
  - `Commons.Analysis.Convolution.norm_sq_ofReal_cast_local` (private)
- `Submission/Commons/Analysis/Convolution/tendsto_lintegral_convolution_sub_sq.lean`
  - `Commons.Analysis.Convolution.ofReal_norm_sq_eq`
  - `Commons.Analysis.Convolution.tendsto_lintegral_convolution_sub_sq`
  - `Commons.Analysis.Convolution.tendsto_lintegral_translate_sub`
- `Submission/Commons/Analysis/Fourier/gaussian_psf_core.lean`
  - `Commons.Analysis.Fourier.EuE`
- `Submission/Commons/Analysis/Fourier/zpow_summable_gauss_matrix.lean`
  - `Commons.Analysis.Fourier.ZpowSummableGaussMatrix.E`
  - `Commons.Analysis.Fourier.ZpowSummableGaussMatrix.intVec`
- `Submission/Commons/Analysis/Gaussian/gaussian_kernel_partial_bounds.lean`
  - `Commons.Analysis.Gaussian.abs_le_w` (private)
  - `Commons.Analysis.Gaussian.one_le_w` (private)
  - `Commons.Analysis.Gaussian.pow4_le_w` (private)
  - `Commons.Analysis.Gaussian.sq_le_w` (private)
- `Submission/Commons/Analysis/GaussianMeasure/brascamp_lieb_truncated.lean`
  - `Commons.Analysis.GaussianMeasure.integrable_condMean_mul_exp_neg_marg`
  - `Commons.Analysis.GaussianMeasure.integrable_condMean_mul_sliceMass`
- `Submission/Commons/Analysis/GaussianMeasure/creation_energy_bound_even_of_smooth.lean`
  - `Commons.Analysis.GaussianMeasure.continuous_gradF` (private)
- `Submission/Commons/Analysis/GaussianMeasure/ehrhard_inequality_one_convex.lean`
  - `Commons.Analysis.GaussianMeasure.gauss1` (private)
- `Submission/Commons/Analysis/GaussianMeasure/integral_mul_mvpoly_eq_zero_of_hermite.lean`
  - `Commons.Analysis.GaussianMeasure.hermPoly` (private)
- `Submission/Commons/Analysis/GaussianMeasure/mehler_operator_contraction_l2.lean`
  - `Commons.Analysis.GaussianMeasure.mehler_aux` (private)
- `Submission/Commons/Analysis/GaussianMeasure/multivariate_hermite_norm.lean`
  - `Commons.Analysis.GaussianMeasure.norm_sq_eq_sum_sq` (private)
- `Submission/Commons/Analysis/GaussianMeasure/second_moment_offdiagonal.lean`
  - `Commons.Analysis.GaussianMeasure.E` (private)
- `Submission/Commons/Analysis/Integral/sq_integral_mul_le_integral_sq_mul.lean`
  - `Commons.Analysis.Integral.sq_integral_mul_le_integral_sq_mul`
- `Submission/Commons/GeometryOfNumbers/urysohn_inequality.lean`
  - `Commons.GeometryOfNumbers.supp_sub_le`
- `Submission/Commons/Lattice/Counting/finite_pure_sublattices_gram.lean`
  - `Commons.Lattice.Counting.E`
  - `Commons.Lattice.Counting.Q`
- `Submission/Commons/Lattice/Counting/finite_sublattices_gram_le.lean`
  - `Commons.Lattice.Counting.Eu`
- `Submission/Commons/Lattice/Determinant/gram_det_independent.lean`
  - `Commons.Lattice.Determinant.Eu`
- `Submission/Commons/Lattice/Discrete/discreteTopology_quotLattice.lean`
  - `Commons.Lattice.Discrete.E`
- `Submission/Commons/Lattice/Minkowski/bounded_basis_covolume_one.lean`
  - `Commons.Lattice.Minkowski.EuBB`
  - `Commons.Lattice.Minkowski.finrank_euclid`
  - `Commons.Lattice.Minkowski.finrank_lattice_euclid`
- `Submission/Commons/Lattice/Minkowski/bounded_basis_of_bounded_realizers.lean`
  - `Commons.Lattice.Minkowski.bbbr.EuBB`
  - `Commons.Lattice.Minkowski.bbbr.proj_orth_eq_zero_of_mem'`
- `Submission/Commons/Lattice/PoissonSummation/lattice_psf.lean`
  - `Commons.Lattice.PoissonSummation.Eu`
- `Submission/Commons/Lattice/PoissonSummation/lattice_shifted_mass_le.lean`
  - `Commons.Lattice.PoissonSummation.lmassCoordFun`
  - `Commons.Lattice.PoissonSummation.lmassCoordFun_apply`
  - `Commons.Lattice.PoissonSummation.lmassE`
  - `Commons.Lattice.PoissonSummation.lmass_coord_of_basis`
  - `Commons.Lattice.PoissonSummation.lmass_norm_sq`
  - `Commons.Lattice.PoissonSummation.lmass_norm_sq_sum_sq`
- `Submission/Commons/Lattice/PoissonSummation/lattice_shifted_mass_le_rank.lean`
  - `Commons.Lattice.PoissonSummation.lsmCoord`
  - `Commons.Lattice.PoissonSummation.lsmE`
  - `Commons.Lattice.PoissonSummation.lsmSpan`
- `Submission/Commons/Measure/Analytic/analyticSet_exists_measurable_hull.lean`
  - `Commons.Measure.Analytic.pre_zero`
- `Submission/Filtration.lean`
  - `Submission.Filtration.chordv`
  - `Submission.Filtration.hull_of_minimizers`
- `Submission/Fix/IntegrableMehlerSq.lean`
  - `Commons.Analysis.GaussianMeasure.integrable_mehler_of_integrable`
- `Submission/Poisson.lean`
  - `Submission.Poisson.IsInt`
  - `Submission.Poisson.rhoVal`
- `Submission/QuotientLattice.lean`
  - `Submission.QuotientLattice.fullrank_finrank`
  - `Submission.QuotientLattice.mass`
  - `Submission.QuotientLattice.starProjection_orthogonal_eq_zero_of_mem`
- `Submission/ShapeDeriv.lean`
  - `Submission.ShapeDeriv.fA`
- `Submission/StableOpen.lean`
  - `Submission.StableOpen.csMatℤ`
- `Submission/Transport.lean`
  - `Submission.Transport.realSpan_finrank`
- `Submission/VoronoiMeasure.lean`
  - `Submission.VoronoiMeasure.rho_eq_ambient_sum`

### Declaration renames

`Commons.Analysis.Sobolev.locallyIntegrable_of_hasCompactSupport_memLp` became `Commons.Analysis.Sobolev.locallyIntegrable_of_memLp_euclidean`. The proof derives local integrability from
`MemLp` on a locally finite Euclidean measure. Its statement drops the
unused compact-support witness. The declaration stays in its original
module.

In `Submission/Commons/Analysis/GaussianMeasure/ehrhard_inequality_one_convex.lean`,
the private `Commons.Analysis.GaussianMeasure.integral_gauss1` became
`Commons.Analysis.GaussianMeasure.integral_gauss_density`. The renamed lemma
uses `gaussMeasure_integral` for the density formula.

In `Submission/StablePrecompact.lean`, `Submission.StablePrecompact.stable_meets_delegation_hypotheses`
became `Submission.StablePrecompact.stable_covolume_one_norm_ge_one_of_rank_eq`
with the same statement and proof.

### Unreachable declarations retained for elaboration

- `Commons.Analysis.Fourier.ZpowSummableGaussMatrix.matrixMulVecLinearEquiv_apply` in `Submission.Commons.Analysis.Fourier.zpow_summable_gauss_matrix`.
  Its simplifier registration supplies the matrix-vector identity in `zpow_summable_gauss_matrix`.
- `Commons.Lattice.Module.basisExtensionPureRankHelpers.submoduleSubtypeInt_apply` in `Submission.Commons.Lattice.Module.basis_extension_pure_rank`.
  Its simplifier registration reduces the submodule inclusion in `basis_extension_pure_rank`.
- `Submission.Poisson.innerBilin_apply` in `Submission.Poisson`.
  The proof of `mem_dual_iff_bilin` names it in a simplifier call.
