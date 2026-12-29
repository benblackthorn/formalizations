module

public import Order25ProfileOrdinaryFibre
public import Order25PrintedProfileCore
public import Order25LinesBothIndex
import Order25OverlapActor
import Order25OverlapClasses
import Order25LinesActor
import Order25LinesClasses
import Order25LinesPalette

/-! Count the ordinary classes in profile 00000. -/

public section
noncomputable section
namespace LegendrePairs.Order25.Lines.Orbit.Pointed

open Order25.RowIncidence.Geometry (Labels read)
open Order25.RowIncidence.Physical (Both both_point pairwise transport)
open LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity (printedProfile)

private def identityLabels : Labels := fun _ => ⟨Equiv.refl F,rfl,rfl⟩

private theorem identity_read : read identityLabels = printedProfile 0 := by
  funext k
  apply Equiv.ext
  intro s
  exact ((show ∀ k s : F, printedProfile 0 k s = s by decide) k s).symm

/-- Send a two-arm representative to the literal identity chart. The row pullback
is chosen from its own zeroth ray. The offset travels with that same actor. -/
private theorem place_plain (B : Chart) (h : Both (q (point B))) :
    ∃ X : Raw, q (point ⟨read identityLabels,X⟩) = q (point B) := by
  let g : Gamma := ((B.π 0).symm,⟨1,by decide⟩,0)
  have cancel : g.1.trans (B.π 0) = Equiv.refl F := by
    apply Equiv.ext
    intro s
    exact (B.π 0).apply_symm_apply s
  have directions : palette (pull g B).π = palette (read identityLabels) := by
    funext k
    have equal := (pairwise B.π).mp ((both_point B).mp h) (clock g k) 0
    have ht := (transport g.1 (B.π (clock g k)) (B.π 0)).mpr equal
    rw [cancel] at ht
    exact ht
  have samePoint : point (pull g B) = point ⟨read identityLabels,(pull g B).D⟩ :=
    (point_eq _ _).mpr ⟨(palette_eq _ _).mp directions,Residual.refl _ _⟩
  exact ⟨(pull g B).D,((same _ _).mpr ⟨g,(act_point g B).trans samePoint⟩).symm⟩

private theorem plain_both (x : ClassImage identityLabels) : Both x.val := by
  obtain ⟨z,rfl⟩ := code_onto identityLabels x
  obtain ⟨X,rfl⟩ := project_onto (read identityLabels) z
  rw [code_project,both_point]
  exact (pairwise (read identityLabels)).mpr (fun _ _ => rfl)

private def toBoth (x : ClassImage identityLabels) : Compare.TwoArm := ⟨x.val,plain_both x⟩

private theorem toBoth_bijective : Function.Bijective toBoth := by
  constructor
  · intro x y e
    apply Subtype.ext
    exact congrArg (fun z : Compare.TwoArm => z.val) e
  · rintro ⟨c,hc⟩
    obtain ⟨u,rfl⟩ := onto c
    obtain ⟨B,rfl⟩ := point_onto u
    obtain ⟨X,hX⟩ := place_plain B hc
    exact ⟨code identityLabels (project (read identityLabels) X),
      Subtype.ext ((code_project identityLabels X).trans hX)⟩

/-- The full ordinary fibre at 00000 is the subtype of ordinary row-arm classes
that also have column translations. It is not the quotient by transposition. -/
def ordinary00000TwoArm : OrdinaryFibre (printedProfile 0) ≃ Compare.TwoArm := by
  rw [← identity_read]
  exact (quotientEquiv identityLabels).trans (Equiv.ofBijective toBoth toBoth_bijective)

end LegendrePairs.Order25.Lines.Orbit.Pointed

namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

open LegendrePairs.Order25.Lines.Orbit.Pointed (OrdinaryFibre ordinary00000TwoArm)

/-- The plain ordinary count uses the same original two-arm quotient. It does
not infer a local count by subtracting the nine nonconstant profiles. -/
theorem ordinary00000_card : Nat.card (OrdinaryFibre (printedProfile 0)) = 5536 :=
  (Nat.card_congr ordinary00000TwoArm).trans
    LegendrePairs.Order25.Lines.Orbit.Compare.both_card

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
