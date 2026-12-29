module

public import Order25SpectrumInterpolate
public import Order25BothCubicCoeffOrbit
import Order25PlainActorAffine
import Order25SpectrumCoefficientAction
import Order25PlainStripMoments
import Order25FifthProfileQuot
import Order25FifthProfileClassification
import Mathlib.Algebra.Field.ZMod

/-! Relate the coefficient orbits under affine substitutions to the phase orbits in the
quotient. -/

public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
open LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale renaming
  Triple → Coeff

open LegendrePairs.Order25.FifthCensus.ProfileData
  (plain Phases page orbit page_iff membership move key pull aligned stabilizes plainActorAffine)
open LegendrePairs.Order25.FifthCensus.SparseCoefficientOrbit
  (CoeffOrbit movedCoeffs both_cubic_coeff_orbit_card)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The stabilizer orbit of a sparse constant-profile phase in the gauge quotient. -/
abbrev TablePageOrbit (p : Coeff) :=
  {q : Phases plain // q ∈ orbit plain (axes (sparse p.1 p.2.1 p.2.2))}

/-- Send a transformed coefficient triple to the gauge class of its sparse phase. -/
def tablePage (p : Coeff) (q : CoeffOrbit p) : TablePageOrbit p :=
  ⟨page plain (axes (sparse q.val.1 q.val.2.1 q.val.2.2)), by
    obtain ⟨u,v,x,y,e⟩ := q.property
    apply (membership plain (axes (sparse p.1 p.2.1 p.2.2))
      (axes (sparse q.val.1 q.val.2.1 q.val.2.2))).mpr
    apply (ordinary_sparse_iff p.1 p.2.1 p.2.2 q.val.1 q.val.2.1 q.val.2.2).mpr
    exact ⟨u.val,v.val,x,y,Units.ne_zero u,Units.ne_zero v,
      congrArg Prod.fst e, congrArg (fun t : Coeff => t.2.1) e,
      congrArg (fun t : Coeff => t.2.2) e⟩⟩

theorem tablePage_injective (p : Coeff) : Function.Injective (tablePage p) := by
  intro a b eq
  obtain ⟨⟨x,y,z⟩,ha⟩ := a
  obtain ⟨⟨X,Y,Z⟩,hb⟩ := b
  have e := congrArg Subtype.val eq
  change page plain (axes (sparse x y z)) = page plain (axes (sparse X Y Z)) at e
  obtain ⟨ex,ey,ez⟩ := (strip_sparse_iff x y z X Y Z).mp
    ((page_iff plain _ _).mp e)
  exact Subtype.ext (Prod.ext ex (Prod.ext ey ez))

theorem tablePage_surjective (p : Coeff) : Function.Surjective (tablePage p) := by
  intro q
  obtain ⟨g,hg,e⟩ := q.property
  have ag : aligned (pull g plain) plain := hg
  obtain ⟨u,v,x,y,hu,hv,hr,hk⟩ := plainActorAffine ag
  let U : Fˣ := Units.mk0 u hu
  let V : Fˣ := Units.mk0 v hv
  let a : CoeffOrbit p := ⟨movedCoeffs U V x y p,U,V,x,y,rfl⟩
  refine ⟨a,Subtype.ext ?_⟩
  have s := (page_iff plain _ _).mpr (scaled_strip p.1 p.2.1 p.2.2 u v x y)
  have m : move g (axes (sparse p.1 p.2.1 p.2.2)) =
      (fun s k => sparse p.1 p.2.1 p.2.2 (u*s+x,v*k+y)) := by
    funext s k
    simp only [move,axes,hr,hk]
  change page plain (axes (sparse
    (u^2*v^2*(p.1+3*p.2.1*x+3*p.2.2*y))
    (u^3*v^2*p.2.1) (u^2*v^3*p.2.2))) = q.val
  exact s.symm.trans ((congrArg (page plain) m).symm.trans e)

/-- Identify the affine coefficient orbit with the corresponding orbit in the phase quotient. -/
def tableOrbitEquiv (p : Coeff) : CoeffOrbit p ≃ TablePageOrbit p :=
  Equiv.ofBijective (tablePage p) ⟨tablePage_injective p,tablePage_surjective p⟩

theorem tablePage_card_eq (p : Coeff) :
    Nat.card (TablePageOrbit p) = Nat.card (CoeffOrbit p) :=
  Nat.card_congr (tableOrbitEquiv p).symm

theorem tableBothPage_card : Nat.card (TablePageOrbit (0,1,1)) = 80 :=
  (tablePage_card_eq (0,1,1)).trans both_cubic_coeff_orbit_card

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
