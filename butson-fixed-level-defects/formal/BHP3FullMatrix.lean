module

public import BHP3FullActual
public import Mathlib.LinearAlgebra.Matrix.ToLin

public section

/- Full matrices in the original Site order, not a quotient by
row phases and not a module with independently varying Galois letters. -/
namespace BHP3Rect.Full
open Spectrum.Listed

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

/-- Commutant of the four nonzero twists of the physical matrix. -/
noncomputable def allMatrices : Submodule ℂ (Matrix Site Site ℂ) :=
  ⨅ u : F, ⨅ _hu : u ≠ 0, commuting (original ζ hζ u)

theorem allMatrices_iff (T : Matrix Site Site ℂ) :
    T ∈ allMatrices ζ hζ ↔
      ∀ u : F, u ≠ 0 → original ζ hζ u * T = T * original ζ hζ u := by
  simp only [allMatrices,Submodule.mem_iInf]; rfl

theorem matrix_iff (T : Matrix Site Site ℂ) :
    Matrix.toLin' T ∈ physicalPair ζ hζ ↔ T ∈ allMatrices ζ hζ := by
  rw [physical_all]
  simp only [op,lin_iff,allMatrices,Submodule.mem_iInf]

/-- Identify the common matrix commutant with the common linear endomorphisms. -/
noncomputable def allLin : allMatrices ζ hζ ≃ₗ[ℂ] physicalPair ζ hζ where
  toFun T := ⟨Matrix.toLin' T.val,(matrix_iff ζ hζ _).mpr T.property⟩
  invFun T := ⟨Matrix.toLin'.symm T.val,(matrix_iff ζ hζ _).mp (by
    rw [Matrix.toLin'.apply_symm_apply]
    exact T.property)⟩
  left_inv T := Subtype.ext (Matrix.toLin'.symm_apply_apply T.val)
  right_inv T := Subtype.ext (Matrix.toLin'.apply_symm_apply T.val)
  map_add' T U := Subtype.ext (map_add Matrix.toLin' T.val U.val)
  map_smul' c T := Subtype.ext (map_smul Matrix.toLin' c T.val)

theorem matrix_dimensions :
    Module.finrank ℂ (commuting (original ζ hζ 1)) = 618 ∧
    Module.finrank ℂ (allMatrices ζ hζ) = 458 :=
  ⟨literal_dimension ζ hζ,(allLin ζ hζ).finrank_eq.trans (physical_dimension ζ hζ)⟩

end BHP3Rect.Full
