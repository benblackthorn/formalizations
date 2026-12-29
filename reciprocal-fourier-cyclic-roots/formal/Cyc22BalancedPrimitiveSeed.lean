module

public import Cyc22BalancedShiftSeed

/-!
# Primitive integral seeds without choosing a number-field basis
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- A minimal nonzero entry at one designated position rules out common
divisibility by 11; some position, not necessarily the same, survives. -/
theorem Seed.primitive {c : Cut} {f : Tab} (h : Seed c f)
    {x i : F} (hv : f x i ≠ 0) :
    ∃ g : Tab, Seed c g ∧ ∃ y j, (g y j : F) ≠ 0 := by
  classical
  let P := fun n : ℕ => ∃ g : Tab, Seed c g ∧ g x i ≠ 0 ∧ (g x i).natAbs = n
  have hp : ∃ n, P n := ⟨_, f, h, hv, rfl⟩
  obtain ⟨g,hg,hz,hs⟩ := Nat.find_spec hp
  refine ⟨g,hg,?_⟩
  by_contra hn
  have hd : ∀ y j, (11 : ℤ) ∣ g y j := by
    intro y j
    have e : (g y j : F) = 0 := Classical.byContradiction fun he => hn ⟨y,j,he⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  choose u hu using hd
  have hk : u x i ≠ 0 := by
    intro e
    exact hz (by rw [hu,e,mul_zero])
  have he : P (u x i).natAbs :=
    ⟨u,hg.cancel (by decide : (11 : ℤ) ≠ 0) hu,hk,rfl⟩
  have le := Nat.find_min' hp he
  have pos : 0 < (u x i).natAbs := Int.natAbs_pos.mpr hk
  rw [hu, Int.natAbs_mul, show (11:ℤ).natAbs = 11 by decide] at hs
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
