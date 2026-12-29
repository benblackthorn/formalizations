module

public import Cyc22DigitsLabelCentralFlatOneTable

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {b c : Bool} {u v y z s t : F} {C N : Keys}

/-- This iff concerns *both* supports. The orbit exclusion is
proved from the actual simultaneous complement, not a marginal. -/
theorem marked_live (m : InBand u v N) (hst : s ≠ t) (hyz : y ≠ z)
    (hm : (pairedRow b {s,t} {y,z},markedColumn c u v N) ∈ sectorMasks q 1) :
    Joint q (pairedRow b {s,t} {y,z},markedColumn c u v N) ↔
      ¬SameOrbit (chart u v N) punctured := by
  refine ⟨fun hj ho => orbit_no_joint m hst hyz hm ho hj,fun hn => ?_⟩
  rcases eligible_of_pair q ⟨_,_,from_marks m hst hyz hm⟩ with h|h|h
  · exact generic_joint m hst hyz hm h
  · exact symmetric_joint m hst hyz hm h
  · exact False.elim (hn h)

open Classical in
/-- Bin value with an extra weight outside the punctured orbit. -/
@[expose] def oneRate (f : ℕ × ℕ → ℤ) (w : ℤ) (C : Keys) (d : ℕ × ℕ) : ℤ :=
  f d + if SameOrbit C punctured then 0 else w

theorem rate_actual (f : ℕ × ℕ → ℤ) (w : ℤ) (m : InBand u v N) (hst : s ≠ t)
    (hyz : y ≠ z)
    (hm : (pairedRow b {s,t} {y,z},markedColumn c u v N) ∈ sectorMasks q 1) :
    taggedPrice q f w (pairedRow b {s,t} {y,z},markedColumn c u v N) =
      oneRate f w (chart u v N) (readAt (chart u v N) (ruler y z s)) := by
  classical
  simp only [taggedPrice,read_original m hst hyz hm,oneRate]
  by_cases ho : SameOrbit (chart u v N) punctured
  · rw [ite_eq_right (orbit_no_joint m hst hyz hm ho),ite_eq_left ho]
  · rw [ite_eq_left ((marked_live m hst hyz hm).mpr ho),ite_eq_right ho]

theorem rate_add (f : ℕ × ℕ → ℤ) (w : ℤ) (hn : ¬SameOrbit C punctured) :
    oneRate f w C = fun d => f d + w := by
  classical
  funext d
  rw [oneRate,ite_eq_right hn]

theorem rate_only (f : ℕ × ℕ → ℤ) (w : ℤ) (ho : SameOrbit C punctured) :
    oneRate f w C = f := by
  classical
  funext d
  rw [oneRate,ite_eq_left ho,add_zero]

theorem route_follows (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) (w : ℤ) (b c : Bool)
    (huv : u ≠ v) (hyz : y ≠ z) (hc : InBand 1 0 C) :
    Follows (routed q f w b c u v y z C) C (oneRate f w C) := by
  classical
  intro s t hst
  have m := restore_band huv hc
  have hs := (unrule_inj hyz).ne hst
  have he := coefficient_gate q b c m hs hyz
  rw [chart_restore huv,rule_after hyz,rule_after hyz] at he
  rw [routed,restore_two,oneCell,slotOne]
  by_cases hp : Collision C s t
  · have hm := he.mpr hp.equal
    rw [ite_eq_left hm,ite_eq_left hp,rate_actual f w m hs hyz hm,chart_restore huv,rule_after hyz]
  · have hn : stencil C s ≠ stencil C t := fun e => hp ⟨hc,hst,e⟩
    rw [ite_eq_right (mt he.mp hn),ite_eq_right hp]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
