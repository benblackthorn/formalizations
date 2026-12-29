module

public import Cyc22DigitsLabelCentralFlatJetDuoTagLift

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

theorem Anchor.kinds (hx : X.Anchor) :
    shiftedKinds X.topTwo (X.gapSum^2) :=
  shifted_kinds hx.clean.2.2 hx.marks

theorem Anchor.column (hx : X.Anchor) {a : F} (ha : X.topTwo = a) :
    X.ColLabel X.gapSum a (10-a) := by
  obtain ⟨hs,hp⟩ := duo_sum_fixed hx.clean.2.2 hx.marks
  change X.topTwo+X.gapTwo = 10 at hp
  rw [ha] at hp
  exact ⟨hs,rfl,ha,eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hp),hx.labels⟩

theorem Anchor.jets (hx : X.Anchor) {a c : F} (ha : X.topTwo = a)
    (hc : X.gapSum^2 = c) :
    DriftJets a (10-a) c 1 (sqr X.y) (sqr X.t) (cub X.y) (cub X.t) := by
  have hd := (hx.column ha).2.2.2.1
  have hm := hx.clean.2.2
  have he := hx.quiet
  unfold Silent at he
  rw [hx.labels] at hm he
  have hj := fixed_drift hx.clean.1 hx.clean.2.1 hx.unit.1 hm hx.marks he
  change rawDrift X.topTwo X.gapTwo (X.gapSum^2) X.y X.t at hj
  rw [rawDrift,hx.unit.1,hx.unit.2,sub_zero,ha,hd,hc] at hj
  exact hj

theorem Anchor.col_zero (hx : X.Anchor) {a : F} (ha : X.topTwo = a)
    (hc : X.gapSum^2 = 0) : X.ColLabel 0 a (10-a) := by
  have he : X.gapSum = 0 := by simpa only [sq,mul_eq_zero,or_self] using hc
  have hh := hx.column ha
  rw [he] at hh
  exact hh

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
