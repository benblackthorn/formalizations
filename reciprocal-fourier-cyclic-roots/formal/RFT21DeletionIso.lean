module

public import RFT21DeletionMaps
public import Mathlib.Algebra.Algebra.Equiv

public section

/- Each composition is the identity on every generator, not merely
   after evaluation at complex points. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Readback
open Pencil
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem up_forms (i : Label G) :
    up G (forms G (X G) i) = forms G (time G (U G)) i := by
  cases i with
  | inl g => exact up_X G g
  | inr χ =>
    change up G (mode G (forward G) (X G) χ) = mode G (forward G) (time G (U G)) χ
    simp only [mode,map_sum,map_mul,(up G).commutes,up_X]

theorem up_against (i : Label G) :
    up G (against G (Z G) i) = against G (unscale G (D G)) i := by
  cases i with
  | inl g =>
    let c : ℂ := -(Fintype.card G : ℂ)
    change up G (algebraMap ℂ (idealScheme G) c * Z G g) =
      algebraMap ℂ (Whole G) c * unscale G (D G) g
    rw [map_mul,(up G).commutes,up_Z]
  | inr χ =>
    change up G (mode G (backward G) (Z G) χ) = mode G (backward G) (unscale G (D G)) χ
    simp only [mode,map_sum,map_mul,(up G).commutes,up_Z]

theorem on_full : (up G).comp (down G) = AlgHom.id ℂ (Whole G) := by
  obtain ⟨hu,hd⟩ := recover_arrays G (full_rows G).linear
  apply slot_ext (full G)
  intro i
  cases i with
  | inl j =>
    change up G (down G (U G j)) = U G j
    rw [down_U,up_forms,hu]
  | inr j =>
    change up G (down G (D G j)) = D G j
    rw [down_D,up_against,hd]

theorem on_original : (down G).comp (up G) = AlgHom.id ℂ (idealScheme G) := by
  apply slot_ext (original G)
  intro i
  cases i with
  | inl g =>
    change down G (up G (X G g)) = X G g
    rw [up_X,time,down_U]; rfl
  | inr g =>
    change down G (up G (Z G g)) = Z G g
    rw [up_Z,unscale,map_mul,(down G).commutes,down_D]
    exact congrFun (unscale_against G (Z G)) g

/-- Equivalence of the original reciprocal algebra and the enlarged graph algebra. -/
def idealEquiv : idealScheme G ≃ₐ[ℂ]
    Deletion.Coords (space G) (origin G) (central G) :=
  AlgEquiv.ofAlgHom (up G) (down G) (on_full G) (on_original G)

theorem dimension_read :
    Module.finrank ℂ (idealScheme G) =
      Module.finrank ℂ (Deletion.Coords (space G) (origin G) (central G)) :=
  (idealEquiv G).toLinearEquiv.finrank_eq

end Readback
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
