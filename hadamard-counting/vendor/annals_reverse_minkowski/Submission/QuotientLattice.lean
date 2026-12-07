-- Modified for the Hadamard counting supplement. See PROVENANCE.md.
module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import ChallengeDeps
public import Submission.Commons.Lattice.PoissonSummation.lattice_shifted_mass_le_rank
public import Submission.Commons.Lattice.Gaussian.orthFam_mass_prod
public import Submission.Commons.Lattice.Discrete.discreteTopology_quotLattice


@[expose] public section

open Module MeasureTheory Metric
open scoped Real BigOperators InnerProductSpace RealInnerProductSpace ENNReal NNReal Pointwise
set_option autoImplicit false
set_option linter.style.haveILetI false

/-!
# Orthogonal quotients of lattices

Project the host lattice onto the orthogonal complement of the real span of a primitive
sublattice. The quotient is discrete when the host lattice is discrete. At any common positive
scale, the host's Gaussian mass is at most the product of the sublattice and quotient masses.
-/

namespace Submission.QuotientLattice

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

noncomputable section

/-! ## Real span of a ℤ-lattice -/

/-- The real span of a `ℤ`-submodule of `E`. -/
def realSpan (ℒ : Submodule ℤ E) : Submodule ℝ E := Submodule.span ℝ (ℒ : Set E)

lemma mem_realSpan {ℒ : Submodule ℤ E} {x : E} (hx : x ∈ ℒ) : x ∈ realSpan ℒ :=
  Submodule.subset_span hx

/-! ## Orthogonal projections onto a subspace and its complement -/

/-- Decomposition of `x` into its components in `S` and `Sᗮ` (orthogonal complement). -/
lemma proj_decomp (S : Submodule ℝ E) (x : E) :
    x = S.starProjection x + Sᗮ.starProjection x := by
  have h : Sᗮ.starProjection x = x - S.starProjection x := by
    rw [Submodule.starProjection_orthogonal' S]
    rfl
  rw [h]
  abel

/-- The component in `Sᗮ` of `x` equals `x` minus the component in `S`. -/
lemma proj_orth_comp (S : Submodule ℝ E) (x : E) :
    Sᗮ.starProjection x = x - S.starProjection x := by
  rw [Submodule.starProjection_orthogonal' S]
  rfl

/-- For `x` with orthogonal components `a ∈ S` and `b ∈ Sᗮ`, the norm squares add. -/
lemma norm_sq_orthogonal_add (S : Submodule ℝ E) {a b : E} (ha : a ∈ S) (hb : b ∈ Sᗮ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have horth : ⟪a, b⟫_ℝ = 0 := ((Submodule.mem_orthogonal (K := S) b).mp hb) a ha
  simpa [horth] using norm_add_sq (𝕜 := ℝ) (x := a) (y := b)

/-- Square of the norm decomposes over the orthogonal decomposition `E = S ⊕ Sᗮ`. -/
lemma norm_sq_proj_add (S : Submodule ℝ E) (x : E) :
    ‖x‖ ^ 2 = ‖S.starProjection x‖ ^ 2 + ‖Sᗮ.starProjection x‖ ^ 2 := by
  have hx : x = S.starProjection x + Sᗮ.starProjection x := proj_decomp S x
  have hS : S.starProjection x ∈ S := Submodule.starProjection_apply_mem S x
  have hSo : Sᗮ.starProjection x ∈ Sᗮ := Submodule.starProjection_apply_mem Sᗮ x
  calc
    ‖x‖ ^ 2 = ‖S.starProjection x + Sᗮ.starProjection x‖ ^ 2 := by rw [← hx]
    _ = ‖S.starProjection x‖ ^ 2 + ‖Sᗮ.starProjection x‖ ^ 2 :=
      norm_sq_orthogonal_add S hS hSo

/-- The orthogonal projection onto a subspace does not increase the norm. -/
lemma norm_starProjection_le (S : Submodule ℝ E) (x : E) : ‖S.starProjection x‖ ≤ ‖x‖ := by
  have h : ‖x‖ ^ 2 = ‖S.starProjection x‖ ^ 2 + ‖Sᗮ.starProjection x‖ ^ 2 := norm_sq_proj_add S x
  nlinarith [sq_nonneg ‖Sᗮ.starProjection x‖, norm_nonneg x, norm_nonneg (S.starProjection x)]

/-- Projection onto `S` kills elements of the orthogonal complement of `S`. -/
lemma starProjection_eq_zero_of_mem_orthogonal (S : Submodule ℝ E) {x : E} (hx : x ∈ Sᗮ) :
    S.starProjection x = 0 := by
  simpa using (Submodule.eq_starProjection_of_mem_orthogonal (K := S) (u := x) (v := 0)
    (Submodule.zero_mem S) (by simpa using hx))

/-! ## Orthogonal projection of an integer submodule -/

/-- The orthogonal projection of `ℒ` onto `Sᗮ`. If `ℒ` is discrete and
`S = realSpan ℒ'` for a primitive sublattice `ℒ'`, this projection represents
the discrete quotient lattice `ℒ/ℒ'`. -/
def quotLattice (ℒ : Submodule ℤ E) (S : Submodule ℝ E) : Submodule ℤ E :=
  ℒ.map ((Sᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ)

/-- Elements of the quotient lattice lie in the orthogonal complement of `S`. -/
lemma quotLattice_le_orthogonal (ℒ : Submodule ℤ E) (S : Submodule ℝ E) :
    quotLattice ℒ S ≤ Sᗮ.restrictScalars ℤ := by
  intro x hx
  rcases (Submodule.mem_map.mp hx) with ⟨y, hy, rfl⟩
  exact Submodule.starProjection_apply_mem Sᗮ y

/-- Membership in the quotient lattice. -/
lemma mem_quotLattice {ℒ : Submodule ℤ E} {S : Submodule ℝ E} {x : E} :
    x ∈ quotLattice ℒ S ↔ ∃ y ∈ ℒ, Sᗮ.starProjection y = x := by
  constructor
  · intro hx
    rcases (Submodule.mem_map.mp hx) with ⟨y, hy, hxy⟩
    exact ⟨y, hy, hxy⟩
  · rintro ⟨y, hy, hxy⟩
    exact Submodule.mem_map.mpr ⟨y, hy, hxy⟩

/-- The projection map from `ℒ` to the quotient lattice (as a map between types). -/
def quotMap (ℒ : Submodule ℤ E) (S : Submodule ℝ E) : ℒ → quotLattice ℒ S :=
  fun y => ⟨Sᗮ.starProjection (y : E), by
    rw [mem_quotLattice]
    exact ⟨y, y.2, rfl⟩⟩

/-- `quotMap` is surjective (by construction). -/
lemma quotMap_surjective (ℒ : Submodule ℤ E) (S : Submodule ℝ E) :
    Function.Surjective (quotMap ℒ S) := by
  intro q
  rcases (mem_quotLattice.mp q.2) with ⟨y, hy, hq⟩
  exact ⟨⟨y, hy⟩, Subtype.ext hq⟩

/-- Ambient-primitive sublattice: `ℒ' = ℒ ∩ spanℝ(ℒ')`. -/
def Primitive (ℒ' ℒ : Submodule ℤ E) : Prop :=
  ∀ x : E, x ∈ ℒ' ↔ x ∈ ℒ ∧ x ∈ realSpan ℒ'

/-- A primitive sublattice is a sublattice. -/
lemma Primitive.le {ℒ' ℒ : Submodule ℤ E} (h : Primitive ℒ' ℒ) : ℒ' ≤ ℒ := by
  intro x hx
  exact (h x).mp hx |>.1

/-- For an ambient-primitive `ℒ' ⊆ ℒ` with `S = span ℒ'`, the kernel of the projection
`ℒ → quotLattice ℒ S` is exactly `ℒ'`. -/
lemma ker_quotMap (ℒ' ℒ : Submodule ℤ E) (S : Submodule ℝ E) (hS : S = realSpan ℒ')
    (hp : Primitive ℒ' ℒ) :
    ∀ x : E, x ∈ ℒ ∧ Sᗮ.starProjection x = 0 ↔ x ∈ ℒ' := by
  intro x
  constructor
  · rintro ⟨hxL, hx0⟩
    have hxy : S.starProjection x = x := by
      rw [proj_orth_comp S x] at hx0
      exact (sub_eq_zero.mp hx0).symm
    have hxS0 : x ∈ S := by simpa [hxy] using (Submodule.starProjection_apply_mem S x)
    have hxS : x ∈ realSpan ℒ' := by simpa [hS] using hxS0
    exact (hp x).mpr ⟨hxL, hxS⟩
  · intro hx
    constructor
    · exact Primitive.le hp hx
    · exact Commons.Lattice.Discrete.proj_orth_eq_zero_of_mem _ S
        (by simpa [hS] using mem_realSpan (ℒ := ℒ') hx)


/-- Multiplication by `α` as a real-linear map. -/
def smulMap (α : ℝ) : E →ₗ[ℝ] E where
  toFun := fun x => α • x
  map_add' := by intro x y; simp [smul_add]
  map_smul' := by intro r x; simp [smul_smul, mul_comm]

/-- The lattice `α • ℒ := {α•x | x ∈ ℒ}` (as a `ℤ`-submodule of `E`). -/
def smulLattice (α : ℝ) (ℒ : Submodule ℤ E) : Submodule ℤ E :=
  ℒ.map ((smulMap α).restrictScalars ℤ)

lemma mem_smulLattice {α : ℝ} {ℒ : Submodule ℤ E} {z : E} :
    z ∈ smulLattice α ℒ ↔ ∃ y ∈ ℒ, α • (y : E) = z := by
  constructor
  · intro hz
    rcases (Submodule.mem_map.mp hz) with ⟨y, hy, hz'⟩
    exact ⟨y, hy, hz'⟩
  · rintro ⟨y, hy, hz'⟩
    exact Submodule.mem_map.mpr ⟨y, hy, hz'⟩

/-- For `α ≠ 0`, scaling is a bijection between `ℒ` and `α•ℒ`. -/
def smulEquiv (α : ℝ) (ℒ : Submodule ℤ E) (hα : α ≠ 0) : ℒ ≃ smulLattice α ℒ where
  toFun := fun y => ⟨α • (y : E), by
    rw [mem_smulLattice]
    exact ⟨y, y.2, rfl⟩⟩
  invFun := fun z => ⟨(α⁻¹ : ℝ) • (z : E), by
    classical
    rcases (mem_smulLattice.mp z.2) with ⟨y0, hy0, hz0⟩
    have hz1 : (α⁻¹ : ℝ) • (z : E) = (y0 : E) := by
      rw [← hz0]
      rw [smul_smul]
      rw [inv_mul_cancel₀ hα, one_smul]
    exact by simpa [hz1] using hy0⟩
  left_inv := by
    intro y
    apply Subtype.ext
    dsimp
    rw [smul_smul]
    rw [inv_mul_cancel₀ hα, one_smul]
  right_inv := by
    intro z
    apply Subtype.ext
    dsimp
    rw [smul_smul]
    rw [mul_inv_cancel₀ hα, one_smul]

/-- The Gaussian sum over a discrete lattice `ℒ` is summable at positive scale. -/
lemma summable_mass (ℒ : Submodule ℤ E) [DiscreteTopology ℒ] (s : ℝ) (hs : 0 < s) :
    Summable (fun y : ℒ => rexp (-Real.pi * ‖(y : E)‖ ^ 2 / s ^ 2)) := by
  have hc : 0 < Real.pi / s ^ 2 := by positivity
  have h' : Summable (fun y : ℒ => rexp (-(Real.pi / s ^ 2) * ‖(y : E)‖ ^ 2)) :=
    Commons.Lattice.Summable.summable_exp_neg_mul_norm_sq (c := Real.pi / s ^ 2) hc
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h'

/-- **Scaling a lattice down increases its Gaussian mass**: for `0 < α ≤ 1`,
`ρ_s(ℒ) ≤ ρ_s(α•ℒ)`. -/
lemma mass_le_of_smul {ℒ : Submodule ℤ E} [DiscreteTopology ℒ] (s : ℝ) (hs : 0 < s) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ReverseMinkowski.ρ s ℒ ≤ ReverseMinkowski.ρ s (smulLattice α ℒ) := by
  classical
  let e : ℒ ≃ smulLattice α ℒ := smulEquiv α ℒ (ne_of_gt hα0)
  let f : ℒ → ℝ := fun y => rexp (-Real.pi * ‖(y : E)‖ ^ 2 / s ^ 2)
  let g : ℒ → ℝ := fun y => rexp (-Real.pi * ‖α • (y : E)‖ ^ 2 / s ^ 2)
  have hg_mass : ReverseMinkowski.ρ s (smulLattice α ℒ) = ∑' y : ℒ, g y := by
    dsimp [ReverseMinkowski.ρ, g]
    calc
      (∑' z : smulLattice α ℒ, rexp (-Real.pi * ‖(z : E)‖ ^ 2 / s ^ 2))
          = ∑' y : ℒ, rexp (-Real.pi * ‖((e y : smulLattice α ℒ) : E)‖ ^ 2 / s ^ 2) := by
            exact (Equiv.tsum_eq e (fun z : smulLattice α ℒ => rexp (-Real.pi * ‖(z : E)‖ ^ 2 / s ^ 2))).symm
      _ = ∑' y : ℒ, rexp (-Real.pi * ‖α • (y : E)‖ ^ 2 / s ^ 2) := by
        apply tsum_congr
        intro y
        congr 1
  have hpt : ∀ y : ℒ, f y ≤ g y := by
    intro y
    dsimp [f, g]
    apply Real.exp_le_exp.mpr
    have hnorm : ‖α • (y : E)‖ ^ 2 ≤ ‖(y : E)‖ ^ 2 := by
      have hnm : ‖α • (y : E)‖ = α * ‖(y : E)‖ := by
        rw [norm_smul]
        rw [Real.norm_eq_abs, abs_of_nonneg hα0.le]
      rw [hnm]
      have hb0 : 0 ≤ ‖(y : E)‖ := norm_nonneg _
      have hmul : α * ‖(y : E)‖ ≤ ‖(y : E)‖ := by
        simpa using (mul_le_of_le_one_left hb0 hα1)
      exact pow_le_pow_left₀ (mul_nonneg hα0.le hb0) hmul 2
    have hpm : Real.pi * ‖α • (y : E)‖ ^ 2 ≤ Real.pi * ‖(y : E)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hnorm (le_of_lt Real.pi_pos)
    have hneg : -Real.pi * ‖(y : E)‖ ^ 2 ≤ -Real.pi * ‖α • (y : E)‖ ^ 2 := by
      simpa [mul_neg, neg_mul] using (neg_le_neg hpm)
    exact div_le_div_of_nonneg_right hneg (sq_nonneg s)
  have hsm_f : Summable f := by
    dsimp [f]
    exact summable_mass ℒ s hs
  have hsm_g : Summable g := by
    have hc : 0 < Real.pi * α ^ 2 / s ^ 2 := by positivity
    have h' : Summable (fun y : ℒ => rexp (-(Real.pi * α ^ 2 / s ^ 2) * ‖(y : E)‖ ^ 2)) :=
      Commons.Lattice.Summable.summable_exp_neg_mul_norm_sq (c := Real.pi * α ^ 2 / s ^ 2) hc
    have hg' : g = (fun y : ℒ => rexp (-(Real.pi * α ^ 2 / s ^ 2) * ‖(y : E)‖ ^ 2)) := by
      funext y
      dsimp [g]
      congr 1
      have hnm : ‖α • (y : E)‖ ^ 2 = α ^ 2 * ‖(y : E)‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0.le]
        ring
      rw [hnm]
      field_simp [ne_of_gt hs]
    rw [hg']
    exact h'
  have hsum_le : (∑' y : ℒ, f y) ≤ ∑' y : ℒ, g y := Summable.tsum_le_tsum hpt hsm_f hsm_g
  calc
    ReverseMinkowski.ρ s ℒ = ∑' y : ℒ, f y := by rfl
    _ ≤ ∑' y : ℒ, g y := hsum_le
    _ = ReverseMinkowski.ρ s (smulLattice α ℒ) := hg_mass.symm





/-- A choice of representatives: a section of `quotMap`. -/
noncomputable def sect (ℒ : Submodule ℤ E) (S : Submodule ℝ E) : quotLattice ℒ S → ℒ :=
  fun v => Classical.choose (quotMap_surjective ℒ S v)

/-- The section satisfies `quotMap (sect v) = v`. -/
lemma sect_spec (ℒ : Submodule ℤ E) (S : Submodule ℝ E) (v : quotLattice ℒ S) :
    quotMap ℒ S (sect ℒ S v) = v :=
  Classical.choose_spec (quotMap_surjective ℒ S v)

/-- Projecting the section value of a quotient vector recovers that vector. -/
lemma sect_proj (ℒ : Submodule ℤ E) (S : Submodule ℝ E) (v : quotLattice ℒ S) :
    Sᗮ.starProjection ((sect ℒ S v : ℒ) : E) = (v : E) := by
  have hval := congrArg (fun z : quotLattice ℒ S => (z : E)) (sect_spec ℒ S v)
  simpa [quotMap] using hval

/-- Elements of `ℒ'` belong to its real span, so they project to zero in its orthogonal complement. -/
lemma prim_proj_zero {ℒ' : Submodule ℤ E} (S : Submodule ℝ E) (hS : S = realSpan ℒ')
    (x : ℒ') : Sᗮ.starProjection ((x : ℒ') : E) = 0 := by
  exact Commons.Lattice.Discrete.proj_orth_eq_zero_of_mem _ S
    (by simpa [hS] using mem_realSpan (ℒ := ℒ') x.2)

/-- For primitive `ℒ' ⊆ ℒ`, `quotMap` sends the sum `sect v + x` (with `x ∈ ℒ'`) to `v`. -/
lemma quotMap_add_prim {ℒ' ℒ : Submodule ℤ E} (S : Submodule ℝ E) (hS : S = realSpan ℒ')
    (hp : Primitive ℒ' ℒ) (v : quotLattice ℒ S) (x : ℒ') :
    quotMap ℒ S (⟨(sect ℒ S v : E) + (x : E), by
      exact Submodule.add_mem _ (sect ℒ S v).2 (Primitive.le hp x.2)⟩) = v := by
  apply Subtype.ext
  dsimp [quotMap]
  calc
    Sᗮ.starProjection (((sect ℒ S v : ℒ) : E) + ((x : ℒ') : E))
        = Sᗮ.starProjection ((sect ℒ S v : ℒ) : E) + Sᗮ.starProjection ((x : ℒ') : E) := by
          rw [map_add]
    _ = (v : E) := by rw [sect_proj ℒ S v, prim_proj_zero S hS x]; simp

/-- For `y : ℒ`, `y − sect (quotMap y)` has value-level projection zero and lies in `ℒ'`. -/
lemma sub_sect_mem_prim {ℒ' ℒ : Submodule ℤ E} (S : Submodule ℝ E) (hS : S = realSpan ℒ')
    (hp : Primitive ℒ' ℒ) (y : ℒ) :
    (y : E) - (sect ℒ S (quotMap ℒ S y) : E) ∈ ℒ' := by
  let sy : ℒ := sect ℒ S (quotMap ℒ S y)
  have hsub : (y : E) - (sy : E) ∈ ℒ := by
    exact Submodule.sub_mem _ y.2 sy.2
  have hproj : Sᗮ.starProjection ((y : E) - (sy : E)) = 0 := by
    rw [map_sub]
    have hsy : Sᗮ.starProjection ((sect ℒ S (quotMap ℒ S y) : ℒ) : E) =
        Sᗮ.starProjection ((y : ℒ) : E) := by
      have hv := congrArg (fun z : quotLattice ℒ S => (z : E)) (sect_spec ℒ S (quotMap ℒ S y))
      simpa [quotMap] using hv
    rw [hsy]
    abel
  exact (ker_quotMap ℒ' ℒ S hS hp ((y : E) - (sy : E))).mp ⟨hsub, hproj⟩

/-- Forward map of the coset bijection: `(y', v) ↦ y' + sect v ∈ ℒ`. -/
noncomputable def cosetTo {ℒ' ℒ : Submodule ℤ E} (S : Submodule ℝ E)
    (hp : Primitive ℒ' ℒ) : (ℒ' × quotLattice ℒ S) → ℒ :=
  fun p => ⟨(sect ℒ S p.2 : E) + (p.1 : E), by
    exact Submodule.add_mem _ (sect ℒ S p.2).2 (Primitive.le hp p.1.2)⟩

/-- Inverse map of the coset bijection: `y ↦ (y − sect (quotMap y), quotMap y)`. -/
noncomputable def cosetInv {ℒ' ℒ : Submodule ℤ E} (S : Submodule ℝ E) (hS : S = realSpan ℒ')
    (hp : Primitive ℒ' ℒ) : ℒ → (ℒ' × quotLattice ℒ S) :=
  fun y => ⟨⟨(y : E) - (sect ℒ S (quotMap ℒ S y) : E), sub_sect_mem_prim S hS hp y⟩,
    quotMap ℒ S y⟩

lemma coset_left_inv {ℒ' ℒ : Submodule ℤ E} (S : Submodule ℝ E) (hS : S = realSpan ℒ')
    (hp : Primitive ℒ' ℒ) (p : ℒ' × quotLattice ℒ S) :
    cosetInv S hS hp (cosetTo S hp p) = p := by
  apply Prod.ext
  · apply Subtype.ext
    dsimp [cosetInv, cosetTo]
    rw [quotMap_add_prim S hS hp p.2 p.1]
    abel
  · apply Subtype.ext
    dsimp [cosetInv, cosetTo]
    exact congrArg (fun z : quotLattice ℒ S => (z : E)) (quotMap_add_prim S hS hp p.2 p.1)

lemma coset_right_inv {ℒ' ℒ : Submodule ℤ E} (S : Submodule ℝ E) (hS : S = realSpan ℒ')
    (hp : Primitive ℒ' ℒ) (y : ℒ) :
    cosetTo S hp (cosetInv S hS hp y) = y := by
  apply Subtype.ext
  dsimp [cosetInv, cosetTo]
  abel

/-- The `ℒ'`-coset decomposition of `ℒ` over the quotient `Q = quotLattice ℒ S`:
`(y', v) ↦ y' + s(v)` is a bijection `ℒ' × Q ≃ ℒ` for primitive `ℒ'`. -/
noncomputable def cosetEquiv {ℒ' ℒ : Submodule ℤ E} (S : Submodule ℝ E) (hS : S = realSpan ℒ')
    (hp : Primitive ℒ' ℒ) : (ℒ' × quotLattice ℒ S) ≃ ℒ where
  toFun := cosetTo S hp
  invFun := cosetInv S hS hp
  left_inv := coset_left_inv S hS hp
  right_inv := coset_right_inv S hS hp












lemma shifted_inner_le {ℒ : Submodule ℤ E} [DiscreteTopology ℒ] (s : ℝ) (hs : 0 < s)
    (u : E) (hu : u ∈ realSpan ℒ) :
    (∑' y : ℒ, rexp (-Real.pi * ‖(y : E) - u‖ ^ 2 / s ^ 2)) ≤ ReverseMinkowski.ρ s ℒ := by
  dsimp [ReverseMinkowski.ρ]
  exact Commons.Lattice.PoissonSummation.lattice_shifted_mass_le_rank (ℒ := ℒ) s hs u
    (by simpa [realSpan] using hu)

/-- At a common positive scale, the mass of the host lattice is at most the
product of the primitive sublattice and quotient masses. The three lattices
are discrete. The quotient projects the host onto the orthogonal complement
of the sublattice span. -/
theorem mass_le_mul_quot {ℒ' ℒ : Submodule ℤ E} [DiscreteTopology ℒ] [DiscreteTopology ℒ']
    (S : Submodule ℝ E) (hS : S = realSpan ℒ') (hp : Primitive ℒ' ℒ)
    [DiscreteTopology (quotLattice ℒ S)] (s : ℝ) (hs : 0 < s) :
    ReverseMinkowski.ρ s ℒ ≤ ReverseMinkowski.ρ s ℒ' * ReverseMinkowski.ρ s (quotLattice ℒ S) := by
  classical
  let Q : Submodule ℤ E := quotLattice ℒ S
  haveI : DiscreteTopology Q := ‹DiscreteTopology (quotLattice ℒ S)›
  let e : (ℒ' × Q) ≃ ℒ := cosetEquiv S hS hp
  -- value of e p
  have hG : ∀ p : ℒ' × Q, (((e p : ℒ)) : E) = ((sect ℒ S p.2 : ℒ) : E) + ((p.1 : ℒ') : E) := by
    intro p
    dsimp [e, cosetEquiv, cosetTo]
  have hA : ∀ y' : ℒ', ((y' : ℒ') : E) ∈ S := by
    intro y'
    rw [hS]
    exact mem_realSpan (ℒ := ℒ') y'.2
  have hB : ∀ v : Q, ((v : Q) : E) ∈ Sᗮ := by
    intro v
    exact (quotLattice_le_orthogonal ℒ S) v.2
  have hsec : ∀ v : Q, ((sect ℒ S v : ℒ) : E) =
      S.starProjection ((sect ℒ S v : ℒ) : E) + ((v : Q) : E) := by
    intro v
    calc
      ((sect ℒ S v : ℒ) : E) = S.starProjection ((sect ℒ S v : ℒ) : E) +
          Sᗮ.starProjection ((sect ℒ S v : ℒ) : E) :=
            (proj_decomp S ((sect ℒ S v : ℒ) : E))
      _ = S.starProjection ((sect ℒ S v : ℒ) : E) + ((v : Q) : E) := by
        rw [sect_proj ℒ S v]
  have hnorm : ∀ p : ℒ' × Q, ‖(((e p : ℒ)) : E)‖ ^ 2 =
      ‖S.starProjection ((sect ℒ S p.2 : ℒ) : E) + ((p.1 : ℒ') : E)‖ ^ 2 +
        ‖(((p.2 : Q)) : E)‖ ^ 2 := by
    intro p
    have hval : (((e p : ℒ)) : E) = ((sect ℒ S p.2 : ℒ) : E) + ((p.1 : ℒ') : E) := hG p
    have hsec' : ((sect ℒ S p.2 : ℒ) : E) =
        S.starProjection ((sect ℒ S p.2 : ℒ) : E) + ((p.2 : Q) : E) := hsec p.2
    have hdecomp : ((sect ℒ S p.2 : ℒ) : E) + ((p.1 : ℒ') : E) =
        (S.starProjection ((sect ℒ S p.2 : ℒ) : E) + ((p.1 : ℒ') : E)) + ((p.2 : Q) : E) := by
      conv_lhs => rw [hsec']
      abel
    calc
      ‖(((e p : ℒ)) : E)‖ ^ 2 = ‖(((sect ℒ S p.2 : ℒ) : E) + ((p.1 : ℒ') : E))‖ ^ 2 := by rw [hval]
      _ = ‖(S.starProjection ((sect ℒ S p.2 : ℒ) : E) + ((p.1 : ℒ') : E)) + ((p.2 : Q) : E)‖ ^ 2 := by
        rw [hdecomp]
      _ = ‖S.starProjection ((sect ℒ S p.2 : ℒ) : E) + ((p.1 : ℒ') : E)‖ ^ 2 +
          ‖(((p.2 : Q)) : E)‖ ^ 2 := norm_sq_orthogonal_add S
            (Submodule.add_mem _ (Submodule.starProjection_apply_mem S ((sect ℒ S p.2 : ℒ) : E)) (hA p.1))
            (hB p.2)
  have hterm : ∀ p : ℒ' × Q,
      rexp (-Real.pi * ‖(((e p : ℒ)) : E)‖ ^ 2 / s ^ 2) =
        (rexp (-Real.pi * ‖S.starProjection ((sect ℒ S p.2 : ℒ) : E) + ((p.1 : ℒ') : E)‖ ^ 2 / s ^ 2)) *
          rexp (-Real.pi * ‖(((p.2 : Q)) : E)‖ ^ 2 / s ^ 2) := by
    intro p
    rw [hnorm p]
    rw [← Real.exp_add]
    congr 1
    ring
  let A : Q → ℒ' → ℝ := fun v y' =>
    rexp (-Real.pi * ‖S.starProjection ((sect ℒ S v : ℒ) : E) + ((y' : ℒ') : E)‖ ^ 2 / s ^ 2)
  let B : Q → ℝ := fun v => rexp (-Real.pi * ‖(((v : Q)) : E)‖ ^ 2 / s ^ 2)
  let F : ℒ' × Q → ℝ := fun p => rexp (-Real.pi * ‖(((e p : ℒ)) : E)‖ ^ 2 / s ^ 2)
  let F2 : ℒ' × Q → ℝ := fun p => (A p.2) (p.1) * B p.2
  have hF_eq : F = F2 := by
    funext p
    dsimp [F, F2]
    exact hterm p
  have hsmF : Summable F := by
    have hiff := Equiv.summable_iff (e := e)
      (f := fun y : ℒ => rexp (-Real.pi * ‖(y : E)‖ ^ 2 / s ^ 2))
    exact hiff.mpr (summable_mass ℒ s hs)
  have hsmF2 : Summable F2 := by
    rw [← hF_eq]
    exact hsmF
  -- inner shifted-mass bound
  have hinner : ∀ v : Q, (∑' y' : ℒ', A v y') ≤ ReverseMinkowski.ρ s ℒ' := by
    intro v
    let xv : E := S.starProjection ((sect ℒ S v : ℒ) : E)
    have hxv : xv ∈ realSpan ℒ' := by
      dsimp [xv]
      rw [← hS]
      exact Submodule.starProjection_apply_mem S ((sect ℒ S v : ℒ) : E)
    have hle := shifted_inner_le (ℒ := ℒ') s hs (-xv) (Submodule.neg_mem _ hxv)
    dsimp [A]
    simpa [xv, add_comm] using hle
  -- now iterate: Σ' over v of inner sums
  have hsmB : Summable B := by
    dsimp [B]
    exact summable_mass Q s hs
  have hsmh : Summable (fun v : Q => ReverseMinkowski.ρ s ℒ' * B v) := (hsmB.mul_left (ReverseMinkowski.ρ s ℒ'))
  have hpt : ∀ v : Q, (∑' y' : ℒ', F2 (y', v)) ≤ ReverseMinkowski.ρ s ℒ' * B v := by
    intro v
    have hB0 : 0 ≤ B v := by dsimp [B]; positivity
    have hle := hinner v
    calc
      (∑' y' : ℒ', F2 (y', v)) = (∑' y' : ℒ', A v y') * B v := by
        dsimp [F2]
        rw [tsum_mul_right]
      _ ≤ ReverseMinkowski.ρ s ℒ' * B v := by
        exact mul_le_mul_of_nonneg_right hle hB0
  have hg_nonneg : ∀ v : Q, 0 ≤ ∑' y' : ℒ', F2 (y', v) := by
    intro v
    exact tsum_nonneg (fun y' => by dsimp [F2, A, B]; positivity)
  have hsmg : Summable (fun v : Q => ∑' y' : ℒ', F2 (y', v)) :=
    Summable.of_nonneg_of_le hg_nonneg hpt hsmh
  -- main chain
  calc
    ReverseMinkowski.ρ s ℒ = ∑' p : ℒ' × Q, F p := by
      dsimp [ReverseMinkowski.ρ, F]
      rw [← Equiv.tsum_eq e (fun y : ℒ => rexp (-Real.pi * ‖(y : E)‖ ^ 2 / s ^ 2))]
    _ = ∑' p : ℒ' × Q, F2 p := by rw [hF_eq]
    _ = ∑' v : Q, ∑' y' : ℒ', F2 (y', v) := by
      -- swap product order then Fubini
      let sw : Q × ℒ' ≃ ℒ' × Q := Equiv.prodComm Q ℒ'
      have hswap : (∑' q : Q × ℒ', F2 (sw q)) = ∑' p : ℒ' × Q, F2 p := by
        exact Equiv.tsum_eq sw F2
      have hsmsw : Summable (fun q : Q × ℒ' => F2 (sw q)) := by
        exact (Equiv.summable_iff (e := sw) (f := F2)).mpr hsmF2
      calc
        (∑' p : ℒ' × Q, F2 p) = ∑' q : Q × ℒ', F2 (sw q) := hswap.symm
        _ = ∑' v : Q, ∑' y' : ℒ', F2 (sw (v, y')) := by
          exact Summable.tsum_prod hsmsw
        _ = ∑' v : Q, ∑' y' : ℒ', F2 (y', v) := by
          apply tsum_congr
          intro v
          apply tsum_congr
          intro y'
          rfl
    _ ≤ ∑' v : Q, ReverseMinkowski.ρ s ℒ' * B v := Summable.tsum_le_tsum hpt hsmg hsmh
    _ = ReverseMinkowski.ρ s ℒ' * ∑' v : Q, B v := by
      rw [tsum_mul_left]
    _ = ReverseMinkowski.ρ s ℒ' * ReverseMinkowski.ρ s (quotLattice ℒ S) := by rfl

/-- two submodules are elementwise orthogonal -/
def OrthogonalPair (W₁ W₂ : Submodule ℤ E) : Prop :=
  ∀ x : E, x ∈ W₁ → ∀ y : E, y ∈ W₂ → ⟪x, y⟫_ℝ = 0



/-- The internal sum `W₁ ⊔ W₂`. -/
noncomputable def supMod (W₁ W₂ : Submodule ℤ E) : Submodule ℤ E := W₁ ⊔ W₂













/-- Multiplying a discrete lattice by a nonzero real scalar keeps it discrete. -/
lemma discrete_smulLattice (α : ℝ) (hα : α ≠ 0) (ℒ : Submodule ℤ E) [DiscreteTopology ℒ] :
    DiscreteTopology (smulLattice α ℒ) := by
  let f : E → E := fun x => (α⁻¹ : ℝ) • x
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hinj : Function.Injective f := by
    intro x y hxy
    dsimp [f] at hxy
    have hsub : (α⁻¹ : ℝ) • x - (α⁻¹ : ℝ) • y = 0 := by rw [hxy]; abel
    have h' : (α⁻¹ : ℝ) • (x - y) = 0 := by
      rw [smul_sub]
      exact hsub
    have hz : x - y = 0 := (smul_eq_zero.mp h').resolve_left (inv_ne_zero hα)
    exact sub_eq_zero.mp hz
  have hDs : DiscreteTopology (f ⁻¹' (ℒ : Set E)) :=
    DiscreteTopology.preimage_of_continuous_injective (s := (ℒ : Set E)) hcont hinj
  have hset : (f ⁻¹' (ℒ : Set E)) = (smulLattice α ℒ : Set E) := by
    ext z
    constructor
    · intro hz
      change z ∈ smulLattice α ℒ
      rw [smulLattice]
      rw [Submodule.mem_map]
      refine ⟨(α⁻¹ : ℝ) • z, ?_, ?_⟩
      · exact hz
      · dsimp [smulMap]
        rw [smul_smul]
        field_simp [hα]
        simp
    · intro hz
      change z ∈ smulLattice α ℒ at hz
      rw [smulLattice] at hz
      rw [Submodule.mem_map] at hz
      rcases hz with ⟨y, hy, hzy⟩
      dsimp [f]
      have hyz : (α⁻¹ : ℝ) • z = y := by
        dsimp [smulMap] at hzy
        rw [← hzy]
        rw [smul_smul]
        field_simp [hα]
        simp
      simpa [hyz] using hy
  change DiscreteTopology (smulLattice α ℒ : Set E)
  rw [← hset]
  exact hDs


/-- ρ is nonnegative. -/
lemma mass_nonneg (ℒ : Submodule ℤ E) (s : ℝ) : 0 ≤ ReverseMinkowski.ρ s ℒ := by
  dsimp [ReverseMinkowski.ρ]
  exact tsum_nonneg (fun y => by positivity)

/-- Finite product rule over pairwise-orthogonal pieces (local wrapper around the commons
`orthFam_mass_prod`). -/
lemma mass_finFam_prod {k : ℕ} (W : Fin k → Submodule ℤ E) (S : Submodule ℤ E)
    (hS : S = ⨆ i : Fin k, W i) [DiscreteTopology S]
    (horth : ∀ i j : Fin k, i ≠ j → OrthogonalPair (W i) (W j))
    (hdisc : ∀ i : Fin k, DiscreteTopology (W i)) (s : ℝ) (hs : 0 < s) :
    ReverseMinkowski.ρ s S = ∏ i : Fin k, ReverseMinkowski.ρ s (W i) := by
  have horth' : ∀ i j : Fin k, i ≠ j → ∀ x : E, x ∈ W i → ∀ y : E, y ∈ W j → inner ℝ x y = 0 := by
    intro i j hij x hx y hy
    exact horth i j hij x hx y hy
  have h := Commons.Lattice.Gaussian.orthFam_mass_prod (n := n) (W := W) (S := S) hS horth' hdisc s hs
  simpa [ReverseMinkowski.ρ] using h

/-- Scaling each of finitely many pairwise-orthogonal pieces down (0 < αᵢ ≤ 1) can only
increase the Gaussian mass of the internal sum. -/
lemma mass_finFam_le_scaled {k : ℕ} (W : Fin k → Submodule ℤ E) (S : Submodule ℤ E)
    (hS : S = ⨆ i : Fin k, W i) [DiscreteTopology S]
    (horth : ∀ i j : Fin k, i ≠ j → OrthogonalPair (W i) (W j))
    (hdisc : ∀ i : Fin k, DiscreteTopology (W i))
    (α : Fin k → ℝ) (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i ≤ 1)
    (S' : Submodule ℤ E) (hS' : S' = ⨆ i : Fin k, smulLattice (α i) (W i))
    [DiscreteTopology S'] (s : ℝ) (hs : 0 < s) :
    ReverseMinkowski.ρ s S ≤ ReverseMinkowski.ρ s S' := by
  classical
  let W' : Fin k → Submodule ℤ E := fun i => smulLattice (α i) (W i)
  have horth' : ∀ i j : Fin k, i ≠ j → OrthogonalPair (W' i) (W' j) := by
    intro i j hij x hx y hy
    dsimp [W'] at hx hy
    rcases (mem_smulLattice.mp hx) with ⟨x₀, hx₀, hx0⟩
    rcases (mem_smulLattice.mp hy) with ⟨y₀, hy₀, hy0⟩
    have hz : ⟪(x₀ : E), (y₀ : E)⟫_ℝ = 0 := horth i j hij (x₀ : E) hx₀ (y₀ : E) hy₀
    rw [← hx0, ← hy0]
    rw [real_inner_smul_left, real_inner_smul_right]
    rw [hz]
    ring
  have hdisc' : ∀ i : Fin k, DiscreteTopology (W' i) := by
    intro i
    dsimp [W']
    haveI : DiscreteTopology (W i) := hdisc i
    exact discrete_smulLattice (α i) (ne_of_gt (hα0 i)) (W i)
  calc
    ReverseMinkowski.ρ s S = ∏ i : Fin k, ReverseMinkowski.ρ s (W i) := mass_finFam_prod (W := W) (S := S) hS horth hdisc s hs
    _ ≤ ∏ i : Fin k, ReverseMinkowski.ρ s (W' i) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact mass_nonneg (W i) s
      · intro i hi
        dsimp [W']
        exact mass_le_of_smul (ℒ := W i) s hs (hα0 i) (hα1 i)
    _ = ReverseMinkowski.ρ s S' := by
      exact (mass_finFam_prod (W := W') (S := S') (by simpa [W'] using hS') horth' hdisc' s hs).symm


/-- The real span of `W₁` is orthogonal to `W₂`. -/
lemma orth_pair_left_span {W₁ W₂ : Submodule ℤ E} (hop : OrthogonalPair W₁ W₂) :
    ∀ x : E, x ∈ realSpan W₁ → ∀ y : E, y ∈ W₂ → ⟪x, y⟫_ℝ = 0 := by
  intro x hx y hy
  refine Submodule.span_induction (s := (W₁ : Set E))
    (p := fun t (ht : t ∈ Submodule.span ℝ (W₁ : Set E)) => ⟪t, y⟫_ℝ = 0) ?_ ?_ ?_ ?_ hx
  · intro a ha
    exact hop a ha y hy
  · simp
  · intro a b ha hb hpa hpb
    rw [inner_add_left]
    rw [hpa, hpb]
    ring
  · intro r a ha hpa
    rw [real_inner_smul_left]
    rw [hpa]
    ring

/-- The submodule `W₁` is orthogonal to the real span of `W₂`. -/
lemma orth_pair_right_span {W₁ W₂ : Submodule ℤ E} (hop : OrthogonalPair W₁ W₂) :
    ∀ x : E, x ∈ W₁ → ∀ y : E, y ∈ realSpan W₂ → ⟪x, y⟫_ℝ = 0 := by
  intro x hx y hy
  refine Submodule.span_induction (s := (W₂ : Set E))
    (p := fun t (ht : t ∈ Submodule.span ℝ (W₂ : Set E)) => ⟪x, t⟫_ℝ = 0) ?_ ?_ ?_ ?_ hy
  · intro a ha
    exact hop x hx a ha
  · simp
  · intro a b ha hb hpa hpb
    rw [inner_add_right]
    rw [hpa, hpb]
    ring
  · intro r a ha hpa
    rw [real_inner_smul_right]
    rw [hpa]
    ring

/-- The internal sum of two pairwise-orthogonal discrete lattices is discrete. -/
lemma discrete_supMod {W₁ W₂ : Submodule ℤ E} [DiscreteTopology W₁] [DiscreteTopology W₂]
    (hop : OrthogonalPair W₁ W₂) : DiscreteTopology (supMod W₁ W₂) := by
  classical
  let T₁ : Submodule ℝ E := realSpan W₁
  let T₂ : Submodule ℝ E := realSpan W₂
  have hdec : ∀ z : ↥(supMod W₁ W₂),
      T₁.starProjection ((z : E)) ∈ W₁ ∧ T₂.starProjection ((z : E)) ∈ W₂ ∧
      (z : E) = T₁.starProjection ((z : E)) + T₂.starProjection ((z : E)) := by
    intro z
    rcases (Submodule.mem_sup.mp (by simpa [supMod] using z.2)) with ⟨x₁, hx₁, y₁, hy₁, hz⟩
    have hp1x : T₁.starProjection ((z : E)) = x₁ := by
      calc
        T₁.starProjection ((z : E)) = T₁.starProjection (x₁ + y₁) := by rw [hz]
        _ = T₁.starProjection x₁ + T₁.starProjection y₁ := by
          exact map_add (T₁.starProjection : E →ₗ[ℝ] E) x₁ y₁
        _ = x₁ + 0 := by
          congr 1
          · exact (Submodule.starProjection_eq_self_iff (K := T₁)).mpr (by dsimp [T₁]; exact mem_realSpan (ℒ := W₁) hx₁)
          · apply starProjection_eq_zero_of_mem_orthogonal T₁
            rw [Submodule.mem_orthogonal]
            intro u hu
            exact orth_pair_left_span (W₁ := W₁) (W₂ := W₂) hop u (by simpa [T₁] using hu) y₁ hy₁
        _ = x₁ := by simp
    have hp2y : T₂.starProjection ((z : E)) = y₁ := by
      calc
        T₂.starProjection ((z : E)) = T₂.starProjection (x₁ + y₁) := by rw [hz]
        _ = T₂.starProjection x₁ + T₂.starProjection y₁ := by
          exact map_add (T₂.starProjection : E →ₗ[ℝ] E) x₁ y₁
        _ = 0 + y₁ := by
          congr 1
          · apply starProjection_eq_zero_of_mem_orthogonal T₂
            rw [Submodule.mem_orthogonal]
            intro u hu
            rw [real_inner_comm]
            exact orth_pair_right_span (W₁ := W₁) (W₂ := W₂) hop x₁ hx₁ u (by simpa [T₂] using hu)
          · exact (Submodule.starProjection_eq_self_iff (K := T₂)).mpr (by dsimp [T₂]; exact mem_realSpan (ℒ := W₂) hy₁)
        _ = y₁ := by simp
    refine ⟨?_, ?_, ?_⟩
    · rw [hp1x]
      exact hx₁
    · rw [hp2y]
      exact hy₁
    · rw [hp1x, hp2y]
      exact hz.symm
  let dec : ↥(supMod W₁ W₂) → W₁ × W₂ := fun z =>
    (⟨T₁.starProjection ((z : E)), (hdec z).1⟩, ⟨T₂.starProjection ((z : E)), (hdec z).2.1⟩)
  have hinj : Function.Injective dec := by
    intro z w hzw
    apply Subtype.ext
    have hc1 : T₁.starProjection ((z : E)) = T₁.starProjection ((w : E)) := by
      have := congrArg (fun p : W₁ × W₂ => ((p.1 : W₁) : E)) hzw
      simpa [dec] using this
    have hc2 : T₂.starProjection ((z : E)) = T₂.starProjection ((w : E)) := by
      have := congrArg (fun p : W₁ × W₂ => ((p.2 : W₂) : E)) hzw
      simpa [dec] using this
    calc
      (z : E) = T₁.starProjection ((z : E)) + T₂.starProjection ((z : E)) := (hdec z).2.2
      _ = T₁.starProjection ((w : E)) + T₂.starProjection ((w : E)) := by rw [hc1, hc2]
      _ = (w : E) := (hdec w).2.2.symm
  have hcont : Continuous dec := by
    dsimp [dec]
    fun_prop
  exact DiscreteTopology.of_continuous_injective (β := W₁ × W₂) (f := dec) hcont hinj


lemma discreteTopology_of_subsingleton {α : Type*} [TopologicalSpace α] [Subsingleton α] :
    DiscreteTopology α := by
  rw [discreteTopology_iff_forall_isOpen]
  intro s
  classical
  by_cases hne : s.Nonempty
  · have hsU : s = Set.univ := by
      ext x
      constructor
      · intro hx
        trivial
      · intro hx
        rcases hne with ⟨y, hy⟩
        have hxy : x = y := Subsingleton.elim x y
        simpa [hxy] using hy
    rw [hsU]
    exact isOpen_univ
  · have hs_empty : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hs_empty]
    exact isOpen_empty

/-- the zero submodule is discrete -/
lemma discrete_bot : DiscreteTopology (⊥ : Submodule ℤ E) := by
  haveI : Subsingleton (⊥ : Submodule ℤ E) := ⟨fun x y => by
    apply Subtype.ext
    have hx : (x : E) = 0 := (Submodule.mem_bot (R := ℤ)).mp x.2
    have hy : (y : E) = 0 := (Submodule.mem_bot (R := ℤ)).mp y.2
    rw [hx, hy]⟩
  exact discreteTopology_of_subsingleton (α := (⊥ : Submodule ℤ E))

/-- complete-lattice identity: a `Fin (k+1)`-sup splits into the first and remaining pieces -/
lemma iSup_fin_succ_front {α : Type*} [CompleteLattice α] {k : ℕ} (f : Fin (k + 1) → α) :
    (⨆ i : Fin (k + 1), f i) = f 0 ⊔ (⨆ i : Fin k, f (Fin.succ i)) := by
  apply le_antisymm
  · refine iSup_le ?_
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact le_sup_left
    · exact le_trans (le_iSup (fun j : Fin k => f (Fin.succ j)) j) le_sup_right
  · apply sup_le
    · exact le_iSup f 0
    · refine iSup_le ?_
      intro j
      exact le_iSup f (Fin.succ j)

/-- a submodule orthogonal to every member of a family is orthogonal to the family sup -/
lemma orthogonalPair_piece_iSup {ι : Type*} (Q : ι → Submodule ℤ E) {W₀ : Submodule ℤ E}
    (h : ∀ j : ι, OrthogonalPair W₀ (Q j)) : OrthogonalPair W₀ (⨆ j : ι, Q j) := by
  intro x hx y hy
  refine Submodule.iSup_induction (p := Q) (motive := fun y => ⟪x, y⟫_ℝ = 0) hy ?_ ?_ ?_
  · intro j z hz
    exact h j x hx z hz
  · simp
  · intro a b ha hb
    rw [inner_add_right]
    rw [ha, hb]
    ring

lemma iSup_fin0_eq_bot {W : Fin 0 → Submodule ℤ E} :
    (⨆ i : Fin 0, W i) = (⊥ : Submodule ℤ E) := by
  apply le_antisymm
  · refine iSup_le ?_
    intro i
    exfalso
    exact (Nat.not_lt_zero i.val i.isLt)
  · exact bot_le

/-- the internal sup of a finite pairwise-orthogonal family of discrete lattices is discrete -/
lemma discrete_supFam : ∀ (k : ℕ) (W : Fin k → Submodule ℤ E),
    (∀ i j : Fin k, i ≠ j → OrthogonalPair (W i) (W j)) →
    (∀ i : Fin k, DiscreteTopology (W i)) →
    ∀ (S : Submodule ℤ E), S = ⨆ i : Fin k, W i → DiscreteTopology S := by
  intro k
  induction k with
  | zero =>
      intro W horth hdisc S hS
      rw [hS]
      rw [iSup_fin0_eq_bot]
      exact discrete_bot
  | succ k ih =>
      intro W horth hdisc S hS
      have hsplit : (⨆ i : Fin (k + 1), W i) = supMod (W 0) (⨆ j : Fin k, W (Fin.succ j)) := by
        rw [iSup_fin_succ_front (f := fun i : Fin (k + 1) => W i)]
        rfl
      rw [hS, hsplit]
      haveI : DiscreteTopology (W 0) := hdisc 0
      have horthT : ∀ i j : Fin k, i ≠ j → OrthogonalPair (W (Fin.succ i)) (W (Fin.succ j)) := by
        intro i j hij
        exact horth (Fin.succ i) (Fin.succ j) (by intro h; exact hij ((Fin.succ_injective k) h))
      have hdiscT : ∀ i : Fin k, DiscreteTopology (W (Fin.succ i)) := fun i => hdisc (Fin.succ i)
      let Tail : Submodule ℤ E := ⨆ j : Fin k, W (Fin.succ j)
      have hdiscTail : DiscreteTopology Tail := by
        dsimp [Tail]
        exact ih (fun j : Fin k => W (Fin.succ j)) horthT hdiscT Tail (by rfl)
      haveI : DiscreteTopology Tail := hdiscTail
      have hopT : OrthogonalPair (W 0) Tail := by
        dsimp [Tail]
        apply orthogonalPair_piece_iSup (W₀ := W 0) (Q := fun j : Fin k => W (Fin.succ j))
        intro j
        exact horth 0 (Fin.succ j) (by intro h; exact Fin.succ_ne_zero j h.symm)
      exact discrete_supMod hopT


/-- If the host lattice is discrete and the sublattice is primitive, the quotient is discrete. -/
lemma discrete_quotLattice {ℒ' ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (S : Submodule ℝ E) (hS : S = realSpan ℒ') (hp : Primitive ℒ' ℒ) :
    DiscreteTopology (quotLattice ℒ S) := by
  change DiscreteTopology
    (ℒ.map (((Submodule.orthogonal S).starProjection : E →ₗ[ℝ] E).restrictScalars ℤ))
  exact Commons.Lattice.Discrete.discreteTopology_quotLattice (ℒ' := ℒ') (ℒ := ℒ) S
    (by simpa [realSpan] using hS)
    (by intro x; rw [hp x]; simp [← hS])




/-- tail embedding Fin (n-d) ↪ Fin n (shifts by d) -/
noncomputable def tailEmb {n d : ℕ} (hd : d ≤ n) (j : Fin (n - d)) : Fin n :=
  ⟨d + j.val, by omega⟩



lemma finrank_le_of_le {ℒ' ℒ : Submodule ℤ E} (hle : ℒ' ≤ ℒ) [Module.Finite ℤ ℒ] :
    Module.finrank ℤ ℒ' ≤ Module.finrank ℤ ℒ :=
  LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hle)

/-- ambient expansion of a lattice element in any Z-basis of the lattice -/
lemma ambient_basis_expand {ℒ : Submodule ℤ E} {m : ℕ}
    (b : Module.Basis (Fin m) ℤ ℒ) (x : ℒ) :
    (x : E) = ∑ i : Fin m, (b.repr x i : ℤ) • ((b i : ℒ) : E) := by
  classical
  have hsum : (∑ i : Fin m, (b.repr x i : ℤ) • (b i : ℒ)) = x := by
    simp [b.sum_repr x]
  calc
    (x : E) = (ℒ.subtype : ℒ →ₗ[ℤ] E) x := rfl
    _ = (ℒ.subtype : ℒ →ₗ[ℤ] E) (∑ i : Fin m, (b.repr x i : ℤ) • (b i : ℒ)) := by rw [hsum]
    _ = ∑ i : Fin m, (ℒ.subtype : ℒ →ₗ[ℤ] E) ((b.repr x i : ℤ) • (b i : ℒ)) := by rw [map_sum]
    _ = ∑ i : Fin m, (b.repr x i : ℤ) • ((b i : ℒ) : E) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul]
      rfl

/-- The real span of a lattice equals the real span of its chosen integer basis. -/
lemma realSpan_eq_span_basis {ℒ : Submodule ℤ E} [Module.Free ℤ ℒ] [Module.Finite ℤ ℒ] :
    realSpan ℒ = Submodule.span ℝ
      (Set.range (fun i : Fin (finrank ℤ ℒ) => ((Module.finBasis ℤ ℒ i : ℒ) : E))) := by
  classical
  let b := Module.finBasis ℤ ℒ
  apply le_antisymm
  · rw [realSpan]
    exact Submodule.span_le.mpr (by
      intro x hx
      have hExp : ((⟨x, hx⟩ : ℒ) : E) = ∑ i : Fin (finrank ℤ ℒ),
          (b.repr ⟨x, hx⟩ i : ℤ) • ((b i : ℒ) : E) := by
        exact ambient_basis_expand (ℒ := ℒ) (b := b) ⟨x, hx⟩
      have hxval : ((⟨x, hx⟩ : ℒ) : E) = x := rfl
      have hmem : x ∈ Submodule.span ℝ
          (Set.range (fun i : Fin (finrank ℤ ℒ) => ((b i : ℒ) : E))) := by
        rw [← hxval, hExp]
        apply Submodule.sum_mem
        intro i hi
        rw [← (Int.cast_smul_eq_zsmul (R := ℝ) (n := b.repr ⟨x, hx⟩ i) ((b i : ℒ) : E))]
        apply Submodule.smul_mem
        apply Submodule.subset_span
        exact ⟨i, rfl⟩
      exact hmem)
  · rw [realSpan]
    exact Submodule.span_le.mpr (by
      intro x hx
      rcases hx with ⟨i, hx⟩
      rw [← hx]
      exact mem_realSpan (ℒ := ℒ) (b i).2)
/-- the index split map: first d indices (castLE) then the tail -/
noncomputable def finSplitMap {d : ℕ} (hd : d ≤ n) : (Fin d ⊕ Fin (n - d)) → Fin n
  | Sum.inl i => Fin.castLE hd i
  | Sum.inr j => tailEmb (n := n) hd j

lemma finSplitMap_injective {d : ℕ} (hd : d ≤ n) :
    Function.Injective (finSplitMap (n := n) hd) := by
  intro x y hxy
  cases x with
  | inl i =>
      cases y with
      | inl i' =>
          have hv := congrArg Fin.val hxy
          have hv2 : i.val = i'.val := by simpa [finSplitMap, Fin.castLE] using hv
          exact congrArg Sum.inl (Fin.val_injective hv2)
      | inr j =>
          exfalso
          have hv := congrArg Fin.val hxy
          have hi : i.val < d := by exact i.2
          have hj : d ≤ (tailEmb (n := n) hd j).val := by dsimp [tailEmb]; omega
          have hv2 : (Fin.castLE hd i).val = (tailEmb (n := n) hd j).val := by simpa [finSplitMap] using hv
          have hle : (Fin.castLE hd i).val < d := by simp [Fin.castLE]
          omega
  | inr j =>
      cases y with
      | inl i =>
          exfalso
          have hv := congrArg Fin.val hxy
          have hj : d ≤ (tailEmb (n := n) hd j).val := by dsimp [tailEmb]; omega
          have hv2 : (tailEmb (n := n) hd j).val = (Fin.castLE hd i).val := by simpa [finSplitMap] using hv
          have hi : (Fin.castLE hd i).val < d := by simp [Fin.castLE]
          omega
      | inr j' =>
          have hv := congrArg Fin.val hxy
          have hv2 : j.val = j'.val := by
            dsimp [finSplitMap, tailEmb] at hv
            omega
          exact congrArg Sum.inr (Fin.val_injective hv2)











end
end Submission.QuotientLattice
