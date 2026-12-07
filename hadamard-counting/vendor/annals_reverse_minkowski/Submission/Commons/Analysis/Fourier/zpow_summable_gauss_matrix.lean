-- Modified for the Hadamard counting supplement to use notation for coordinate vectors.
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Algebra.Order.Star.Real
public import Submission.Commons.Lattice.Summable.summable_exp_neg_mul_norm_sq

/-! # Gaussian summability on the matrix image of the integer lattice -/

@[expose] public section

open scoped BigOperators
open Matrix

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

namespace Commons.Analysis.Fourier

noncomputable section

local notation "RealCoordinates" n:arg => Fin n → ℝ

/-- The `ℤ`-lattice vector `k : ι → ℤ` as a real vector. -/
def intToReal {ι : Type*} (k : ι → ℤ) : ι → ℝ := fun i => (k i : ℝ)

namespace ZpowSummableGaussMatrix

variable {n : ℕ}

/-- `M.mulVec` as a linear equivalence when `M.det ≠ 0`. -/
def matrixMulVecLinearEquiv (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) :
    RealCoordinates n ≃ₗ[ℝ] RealCoordinates n where
  toFun := fun v => M.mulVec v
  invFun := fun v => M⁻¹.mulVec v
  map_add' := by
    intro x y
    exact M.mulVec_add x y
  map_smul' := by
    intro r x
    exact M.mulVec_smul r x
  left_inv := by
    intro x
    dsimp
    rw [Matrix.mulVec_mulVec]
    rw [Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)]
    simp
  right_inv := by
    intro x
    dsimp
    rw [Matrix.mulVec_mulVec]
    rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)]
    simp

@[simp] lemma matrixMulVecLinearEquiv_apply (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0)
    (v : RealCoordinates n) : matrixMulVecLinearEquiv M hM v = M.mulVec v := rfl

/-- The standard full integer lattice inside `Fin n → ℝ`: all functions with integer values. -/
def stdLattice (n : ℕ) : Submodule ℤ (RealCoordinates n) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))

instance instDiscreteTopology_stdLattice (n : ℕ) : DiscreteTopology (stdLattice n) := by
  dsimp [stdLattice]
  exact ZSpan.discreteTopology_pi_basisFun (ι := Fin n)

lemma intVec_mem_stdLattice (m : Fin n → ℤ) : intToReal m ∈ stdLattice n := by
  change (fun j : Fin n => (m j : ℝ)) ∈ stdLattice n
  dsimp [stdLattice]
  rw [Module.Basis.mem_span_iff_repr_mem (R := ℤ) (S := ℝ) (M := RealCoordinates n)
      (b := Pi.basisFun ℝ (Fin n)) (m := fun j : Fin n => (m j : ℝ))]
  intro i
  rw [Pi.basisFun_repr]
  exact ⟨m i, rfl⟩

/-- The canonical inclusion of the integer vectors into the standard lattice. -/
def intVecLattice (m : Fin n → ℤ) : stdLattice n :=
  ⟨intToReal m, intVec_mem_stdLattice m⟩

/-- The type of integer vectors is in bijection with the standard lattice. -/
def stdLatticeEquiv (n : ℕ) : (Fin n → ℤ) ≃ stdLattice n := Equiv.ofBijective
  (intVecLattice (n := n))
  (by
    constructor
    · intro a b h
      apply funext
      intro j
      have hval := congrArg Subtype.val h
      have h' := congr_fun hval j
      change (a j : ℝ) = (b j : ℝ) at h'
      exact Int.cast_injective h'
    · intro x
      have hx : (x : RealCoordinates n) ∈ stdLattice n := x.2
      have hcoords : ∀ i : Fin n, (x : RealCoordinates n) i ∈ Set.range (algebraMap ℤ ℝ) := by
        intro i
        have hb := (Module.Basis.mem_span_iff_repr_mem (R := ℤ) (S := ℝ) (M := RealCoordinates n)
            (b := Pi.basisFun ℝ (Fin n)) (m := (x : RealCoordinates n))).mp hx
        simpa [Pi.basisFun_repr] using hb i
      let m : Fin n → ℤ := fun i => Classical.choose (hcoords i)
      refine ⟨m, ?_⟩
      apply Subtype.ext
      funext j
      change algebraMap ℤ ℝ (m j) = (x : RealCoordinates n) j
      dsimp [m]
      exact Classical.choose_spec (hcoords j))

/-- For functions `Fin n → ℝ`, `‖w‖² ≤ ∑ᵢ (w i)²` (the `ℓ∞` norm is no larger than `ℓ²`). -/
lemma norm_sq_le_sum_sq (w : RealCoordinates n) : ‖w‖ ^ 2 ≤ ∑ i : Fin n, (w i) ^ 2 := by
  let r : ℝ := Real.sqrt (∑ i : Fin n, (w i) ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hle_i : ∀ i : Fin n, |w i| ≤ r := by
    intro i
    have hterm : (w i) ^ 2 ≤ ∑ j : Fin n, (w j) ^ 2 := by
      exact Finset.single_le_sum (fun j hj => sq_nonneg (w j)) (Finset.mem_univ i)
    calc
      |w i| = Real.sqrt ((w i) ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ ≤ r := by
        dsimp [r]
        exact Real.sqrt_le_sqrt hterm
  have hnorm : ‖w‖ ≤ r := by
    rw [pi_norm_le_iff_of_nonneg hr0]
    intro i
    simpa using hle_i i
  have hnn : 0 ≤ ‖w‖ := norm_nonneg _
  have hr2 : r ^ 2 = ∑ i : Fin n, (w i) ^ 2 := by
    dsimp [r]
    rw [Real.sq_sqrt]
    exact Finset.sum_nonneg (fun i hi => sq_nonneg (w i))
  calc
    ‖w‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hnn hnorm 2
    _ = ∑ i : Fin n, (w i) ^ 2 := hr2

end ZpowSummableGaussMatrix

open ZpowSummableGaussMatrix

/-- For an invertible real `n × n` matrix `M` and `c > 0`, the Gaussian family
`m ↦ exp (-c · Σᵢ (M·m)ᵢ²)` is summable over `m : Fin n → ℤ`.

Reindex by `m ↦ M·m` on the image lattice in `Fin n → ℝ`. The squared supremum norm of a
lattice vector is at most the sum of the squares of its coordinates, so the summable Gaussian
in that norm bounds the family from above. -/
theorem zpow_summable_gauss_matrix (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0)
    (c : ℝ) (hc : 0 < c) :
    Summable (fun m : Fin n → ℤ =>
      Real.exp (-c * (∑ i, ((M.mulVec fun j : Fin n => (m j : ℝ)) i) ^ 2))) := by
  classical
  let A : RealCoordinates n ≃ₗ[ℝ] RealCoordinates n := matrixMulVecLinearEquiv M hM
  let Acl : RealCoordinates n ≃L[ℝ] RealCoordinates n := A.symm.toContinuousLinearEquiv
  let L : Submodule ℤ (RealCoordinates n) := ZLattice.comap ℝ (stdLattice n) (Acl : RealCoordinates n →ₗ[ℝ] RealCoordinates n)
  letI : DiscreteTopology L := by
    dsimp [L]
    exact ZLattice.comap_discreteTopology (K := ℝ) (L := stdLattice n)
      (e := (Acl : RealCoordinates n →ₗ[ℝ] RealCoordinates n)) Acl.continuous Acl.injective
  -- Gaussian over the image lattice L
  let g : L → ℝ := fun z => Real.exp (-c * ‖(z : RealCoordinates n)‖ ^ 2)
  have hsum_g : Summable g := by
    dsimp [g]
    exact Commons.Lattice.Summable.summable_exp_neg_mul_norm_sq (E := RealCoordinates n) (L := L) (c := c) hc
  -- equivalence between the standard lattice and the image lattice
  let f : stdLattice n → L := fun x => ⟨(A : RealCoordinates n → RealCoordinates n) (x : RealCoordinates n), by
      dsimp [L]
      change (Acl : RealCoordinates n →ₗ[ℝ] RealCoordinates n) (A (x : RealCoordinates n)) ∈ stdLattice n
      simpa [Acl] using x.2⟩
  let ginv : L → stdLattice n := fun y => ⟨(A.symm : RealCoordinates n → RealCoordinates n) (y : RealCoordinates n), by
      exact y.2⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x₁ x₂ h
      apply Subtype.ext
      exact A.injective (congrArg Subtype.val h)
    · intro y
      refine ⟨ginv y, ?_⟩
      apply Subtype.ext
      change (A : RealCoordinates n → RealCoordinates n) ((A.symm : RealCoordinates n → RealCoordinates n) (y : RealCoordinates n)) = (y : RealCoordinates n)
      exact A.apply_symm_apply (y : RealCoordinates n)
  let ce : stdLattice n ≃ L := Equiv.ofBijective f hf_bij
  -- pull back the sum over the image lattice to the integer vectors
  let φ : (Fin n → ℤ) ≃ L := (stdLatticeEquiv n).trans ce
  have hφ : ∀ m : Fin n → ℤ, (φ m : RealCoordinates n) = M.mulVec (fun j : Fin n => (m j : ℝ)) := by
    intro m
    calc
      (φ m : RealCoordinates n) = (ce (stdLatticeEquiv n m) : RealCoordinates n) := by rfl
      _ = A ((stdLatticeEquiv n m : RealCoordinates n)) := by rfl
      _ = A (intToReal m) := by rfl
      _ = M.mulVec (intToReal m) := by simp [A]
      _ = M.mulVec (fun j : Fin n => (m j : ℝ)) := by rfl
  have hsum_phi :
      Summable (fun m : Fin n → ℤ => Real.exp (-c * ‖((φ m) : RealCoordinates n)‖ ^ 2)) := by
    change Summable (g ∘ ⇑φ)
    exact (Equiv.summable_iff (f := g) (e := φ)).mpr hsum_g
  -- pointwise domination of the target by the pulled-back Gaussian
  refine Summable.of_nonneg_of_le (fun m => (Real.exp_pos _).le) ?_ hsum_phi
  intro m
  rw [hφ m]
  rw [Real.exp_le_exp]
  have hle := norm_sq_le_sum_sq (M.mulVec (fun j : Fin n => (m j : ℝ)))
  have hc0 : 0 ≤ c := le_of_lt hc
  have hmul : c * ‖M.mulVec (fun j : Fin n => (m j : ℝ))‖ ^ 2 ≤
      c * (∑ i : Fin n, (M.mulVec (fun j : Fin n => (m j : ℝ)) i) ^ 2) :=
    mul_le_mul_of_nonneg_left hle hc0
  nlinarith

end

end Commons.Analysis.Fourier
