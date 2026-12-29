module

public import Cyc22EraseSegreZeroLambda
public import Cyc22EraseSegrePencilLift

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

variable {q a : ℂ}

/-- The same polynomial works on every weighted graph. First take the
    quotient by the section in the universal pencil with g = 1, then
    transport its divisibility identity to an arbitrary graph. -/
theorem graph_open (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (ok : Allowed q a) :
    ∃ P : Param, ev (0:ℂ) P = 1 ∧
      ∀ {R : Type} [CommRing R] [Algebra ℂ R] {s : R} {X Y T : G → R}
        (h : PencilRows q s X Y T) (c : R), c * ev s P = 1 →
          ∃ v : R, v * reference h.family.F (finalPlane q a).coeff = 1 := by
  obtain ⟨P,hP,B,div⟩ :=
    lambda_factor (m := Pencil.universal q) hq rad k₀ ok rfl rfl rfl
  refine ⟨P,hP,?_⟩
  intro R _ _ s X Y T h c live
  obtain ⟨π,hs,hF,_⟩ := Pencil.lift_rows h
  have value : π (reference (Pencil.universal q).F (finalPlane q a).coeff) =
      reference h.family.F (finalPlane q a).coeff := by
    rw [read_ref]
    have same : (fun i j => π ((Pencil.universal q).F i j)) = h.family.F :=
      funext (fun i => funext (hF i))
    rw [same]
  have e := congrArg π div
  change π (Polynomial.aeval (Pencil.embedRaw q Pencil.param) P) = _ at e
  rw [← Polynomial.aeval_algHom_apply,hs,map_mul,value] at e
  refine ⟨c * π B,?_⟩
  calc
    _ = c * (reference h.family.F (finalPlane q a).coeff * π B) := by ring
    _ = 1 := by rw [← e]; exact live

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
