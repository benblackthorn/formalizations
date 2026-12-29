module

public import RFFibreSpecialize

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open MvPolynomial Compactness
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {ι κ : Type*} (F : ι → MvPolynomial ι ℂ) (G : κ → MvPolynomial κ ℂ)

/-- An actual comparison consumes the images of both generic points,
not just a bijection on their residue-field points. -/
structure Pair where
  /-- Point of the second system over the first coordinate algebra. -/
  forward : Point G (CoordRing F)
  /-- Point of the first system over the second coordinate algebra. -/
  back : Point F (CoordRing G)
  undo : baseChange F (liftPoint G forward) back = generic F
  redo : baseChange G (liftPoint F back) forward = generic G

variable {F G} (e : Pair F G)

theorem undo_ring :
    (liftPoint G e.forward).comp (liftPoint F e.back) = AlgHom.id ℂ (CoordRing F) := by
  apply ring_ext F
  change baseChange F (liftPoint G e.forward)
    (baseChange F (liftPoint F e.back) (generic F)) = generic F
  rw [liftPoint_generic, e.undo]

theorem redo_ring :
    (liftPoint F e.back).comp (liftPoint G e.forward) = AlgHom.id ℂ (CoordRing G) := by
  apply ring_ext G
  change baseChange G (liftPoint F e.back)
    (baseChange G (liftPoint G e.forward) (generic G)) = generic G
  rw [liftPoint_generic, e.redo]

/-- Equivalence of coordinate algebras induced by the two inverse points. -/
noncomputable def Pair.pull : CoordRing G ≃ₐ[ℂ] CoordRing F where
  toFun := liftPoint G e.forward
  invFun := liftPoint F e.back
  map_add' := _root_.map_add (liftPoint G e.forward)
  map_mul' := _root_.map_mul (liftPoint G e.forward)
  left_inv := fun x => DFunLike.congr_fun (redo_ring e) x
  right_inv := fun x => DFunLike.congr_fun (undo_ring e) x
  map_smul' := map_smul (liftPoint G e.forward)

theorem pull_cls (g : MvPolynomial κ ℂ) :
    e.pull (cls G g) = aeval e.forward.val g := liftPoint_cls G e.forward g

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
