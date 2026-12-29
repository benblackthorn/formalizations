module

public import Cyc22SquareKeelTouch

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

/-- H has two genuine vacancies and, only in the common-key case,
a third genuine vacancy w. N includes the observed common key 0. -/
structure Profile where
  /-- Flag indicating that the two profile sets meet at zero. -/
  joint : Bool
  /-- First distinguished hole of a profile. -/
  i : Key
  /-- Second distinguished hole of a profile. -/
  j : Key
  /-- Extra hole of a profile when the joint flag is set. -/
  w : Key
  /-- Second key set defining the profile. -/
  N : Finset Key

/-- Four ordered positions for a profile test. -/
structure FourSet where
  /-- First position in the four-key profile test. -/
  a : Key
  /-- Second position in the four-key profile test. -/
  b : Key
  /-- Third position in the four-key profile test. -/
  c : Key
  /-- Fourth position in the four-key profile test. -/
  d : Key

instance : DecidableEq FourSet := fun x y =>
  decidable_of_iff (x.a = y.a ∧ x.b = y.b ∧ x.c = y.c ∧ x.d = y.d) (by
    constructor
    · cases x
      cases y
      simp
    · rintro rfl
      exact ⟨rfl,rfl,rfl,rfl⟩)

/-- Underlying set of the four profile test positions. -/
@[expose] def FourSet.keys (Z : FourSet) : Finset Key := {Z.a,Z.b,Z.c,Z.d}

/-- Pair of holes with the optional extra hole in the joint case. -/
@[expose] def Profile.holes (P : Profile) : Finset Key :=
  if P.joint then insert P.w {P.i,P.j} else {P.i,P.j}

/-- Keys outside the holes and second set with zero added in the joint case. -/
@[expose] def Profile.M (P : Profile) : Finset Key :=
  if P.joint then insert 0 (P.holes ∪ P.N)ᶜ else (P.holes ∪ P.N)ᶜ

/-- Prescribed sizes, distinct holes and the required intersection pattern of a profile. -/
@[expose] def Profile.check (P : Profile) (k : ℕ) : Prop :=
  P.M.card = k ∧ P.M.card + P.N.card = 9 ∧ P.i ≠ P.j ∧ (P.M∪P.N)ᶜ=P.holes ∧
  (if P.joint then (P.M∩P.N={0} ∧ P.w≠P.i ∧ P.w≠P.j) else (P.M∩P.N).card=0)

instance (P : Profile) (k : ℕ) : Decidable (P.check k) := by
  unfold Profile.check
  cases e : P.joint <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> infer_instance

/-- Fixed pair of opposite residues one and ten. -/
@[expose] def Y : Finset Key := {1,10}

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
