module

public import Cyc22BalancedOppositePair

/-!
# A second read at the scale actually recovered from the original row labels
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount_card → band_size

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount → band

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open SevenOne.Balanced

/-- The normalized triples have opposite scales but the common site need
not yet be their center. This predicate contains no frequency assertions. -/
structure Opposite (P : Panel) (r : F) : Prop where
  even : P.X = band r 1 tri
  odd : P.Y = band r (-1) tri

private theorem same_layer {A B : Finset F} {y k r a : F} (hk : k ≠ 0) (ha : a ≠ 0)
    (hb : B.card = 3) (hne : (0:F) ∉ B) (hm : band y 1 (insert 0 A) = band y k (insert 0 B))
    (hA : A = band r (k*a) tri) : B = band (k⁻¹*r) a tri := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    have hv : y+k*x ∈ band y 1 (insert 0 A) := by
      rw [hm]
      exact band_mem.mpr ⟨x,Finset.mem_insert_of_mem hx,rfl⟩
    obtain ⟨u,hu,he⟩ := band_mem.mp hv
    rw [one_mul] at he
    have eq : u = k*x := add_left_cancel he
    rw [eq] at hu
    have hn : x ≠ 0 := by intro hh; subst x; exact hne hx
    have hc := (Finset.mem_insert.mp hu).resolve_left (mul_ne_zero hk hn)
    rw [hA] at hc
    obtain ⟨t,ht,hmul⟩ := band_mem.mp hc
    refine band_mem.mpr ⟨t,ht,?_⟩
    apply mul_left_cancel₀ hk
    rw [mul_add, ← mul_assoc k k⁻¹, mul_inv_cancel₀ hk, one_mul, ← hmul]
    ring
  · rw [band_size _ _ ha,hb]
    decide

/-- The second panel from the same from_mask has the scale recovered from the first.
The two tables are not required to coincide, but U,V,y,z,ε do coincide. -/
theorem opposite_panel {q : C22ProjectiveRoot} {U V : Shore} (p : (U,V) ∈ balancedOne q) :
    ∃ y k z : F, ∃ ε : Fin 2, ∃ (P : Panel) (h : Tab) (r : F),
      k ≠ 0 ∧ Labels U V P y k z ε ∧ Lift P.cut h ∧ Opposite P r := by
  obtain ⟨y,z,ε,chooseLabel⟩ := from_mask p
  obtain ⟨R,v,raw,s⟩ := chooseLabel 1 one_ne_zero
  obtain ⟨r,k,hk,hx,hy⟩ := pair_shape s
  obtain ⟨P,h,marks,t⟩ := chooseLabel k hk
  refine ⟨y,k,z,ε,P,h,k⁻¹*r,hk,marks,t,?_,?_⟩
  · apply same_layer hk one_ne_zero P.nx P.ex (raw.even.symm.trans marks.even)
    rwa [mul_one]
  · apply same_layer hk (show (-1:F) ≠ 0 by decide) P.ny P.ey
      (raw.odd.symm.trans marks.odd)
    rwa [mul_neg_one]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
