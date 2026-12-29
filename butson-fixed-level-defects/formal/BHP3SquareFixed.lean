module

public import BHP3SquareOperator
public import BHP3FullMatrix
public import BHP3FullSeed
public import Mathlib.LinearAlgebra.Matrix.ToLin

public section

/- The fixed space of the literal ordinary square is a matrix
commutant, using the signed inverse at exactly that exponent. -/
namespace BHP3Rect.Square
open Full Paired Spectrum.Listed

/-- Berezin matrix acting linearly on the vector of phase coordinates. -/
@[expose] noncomputable def action {I : Type*} [Fintype I] [DecidableEq I]
    (χ : Phase ℂ) (A : I → I → F) (u : F) :
    ((I × I) → ℂ) →ₗ[ℂ] ((I × I) → ℂ) := Matrix.toLin' (operator χ A u)

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

theorem fixed_iff {u : F} (hu : u ≠ 0) (x : Pair → ℂ) :
    action (phase ζ hζ) ordinary u x = x ↔
      original ζ hζ u * regroup x = regroup x * original ζ hζ u := by
  rw [action, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  rw [← regroup.injective.eq_iff,ordinary_action]
  constructor
  · intro h
    have e := congrArg (fun M : Matrix Site Site ℂ => M * original ζ hζ u) h
    change (original ζ hζ u * (regroup x * original ζ hζ (-u))) * original ζ hζ u =
      regroup x * original ζ hζ u at e
    rw [Matrix.mul_assoc, Matrix.mul_assoc, backward ζ hζ hu, Matrix.mul_one] at e
    exact e
  · intro h
    rw [← Matrix.mul_assoc,h,Matrix.mul_assoc,forward ζ hζ hu,Matrix.mul_one]

theorem fixed_all_iff (x : Pair → ℂ) :
    x ∈ stillAll (action (phase ζ hζ) ordinary) ↔ regroup x ∈ allMatrices ζ hζ := by
  rw [stillAll_iff,allMatrices_iff]
  exact ⟨fun h u hu => (fixed_iff ζ hζ hu x).mp (h u hu),
    fun h u hu => (fixed_iff ζ hζ hu x).mpr (h u hu)⟩

/-- Restrict the regrouping of paired sites to identify the two specified subspaces. -/
private noncomputable def restrictRegroup {S : Submodule ℂ (Pair → ℂ)}
    {T : Submodule ℂ (Matrix Site Site ℂ)} (h : ∀ x, x ∈ S ↔ regroup x ∈ T) :
    S ≃ₗ[ℂ] T where
  toFun x := ⟨regroup x.val, (h _).mp x.property⟩
  invFun Y := ⟨regroup.symm Y.val, (h _).mpr (by
    rw [regroup.apply_symm_apply]
    exact Y.property)⟩
  left_inv x := Subtype.ext (regroup.symm_apply_apply x.val)
  right_inv Y := Subtype.ext (regroup.apply_symm_apply Y.val)
  map_add' x y := Subtype.ext (map_add regroup x.val y.val)
  map_smul' c x := Subtype.ext (map_smul regroup c x.val)

/-- Identify the untwisted fixed space of the tensor square with the single commutant. -/
noncomputable def single :
    still (action (phase ζ hζ) ordinary 1) ≃ₗ[ℂ] commuting (original ζ hζ 1) :=
  restrictRegroup (fun x => fixed_iff ζ hζ (by decide : (1 : F) ≠ 0) x)

/-- Identify the joint fixed space of the tensor square with the four-operator commutant. -/
noncomputable def allFour :
    stillAll (action (phase ζ hζ) ordinary) ≃ₗ[ℂ] allMatrices ζ hζ :=
  restrictRegroup (fixed_all_iff ζ hζ)

theorem square_dimensions :
    Module.finrank ℂ (still (action (phase ζ hζ) ordinary 1)) = 618 ∧
    Module.finrank ℂ (stillAll (action (phase ζ hζ) ordinary)) = 458 := by
  rw [(single ζ hζ).finrank_eq,(allFour ζ hζ).finrank_eq]
  exact matrix_dimensions ζ hζ

theorem seed_action_dimensions :
    Module.finrank ℂ (still (action (phase ζ hζ) Transport.cell 1)) = 19 ∧
    Module.finrank ℂ (stillAll (action (phase ζ hζ) Transport.cell)) = 19 := by
  have h : action (phase ζ hζ) Transport.cell = op ζ hζ := by
    funext u
    rw [action,op,original_eq]
  rw [h]
  exact seed_dimensions ζ hζ

end BHP3Rect.Square
