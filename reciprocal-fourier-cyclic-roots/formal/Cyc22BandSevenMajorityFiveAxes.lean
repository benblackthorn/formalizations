module

public import Cyc22BandSevenMajorityFiveReceiver
public import Cyc22BandSevenMajorityFiveCut
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

open BandEight.NoHole64 (mount mount_card shortPair sectionSteps section_steps)
open BandEight.ConstantRows (oriented_sizes)

theorem pick_bit (U : Shore) (n m : ℕ)
    (hc : U.card = n + m) (hm : majority U = n) :
    ∃ α, (keys U α).card = n ∧ (keys U (opp α)).card = m := by
  obtain ⟨sum,big,_⟩ := oriented_sizes U 0
  rw [show opp (0 : Fin 2) = 1 by decide] at sum big
  by_cases h : (keys U 0).card = n
  · refine ⟨0,h,?_⟩
    rw [show opp (0 : Fin 2) = 1 by decide]
    omega
  · refine ⟨1,?_,?_⟩
    · omega
    · rw [show opp (1 : Fin 2) = 0 by decide]
      omega

theorem normalize_keys (S : Finset K) (z d : K) (hd : d ≠ 0) :
    ∃ T : Finset K, T.card = S.card ∧ S = mount z d T := by
  let T := S.image (pull z d)
  have eq : S = mount z d T := by
    ext y
    constructor
    · intro hy
      exact Finset.mem_image.mpr
        ⟨pull z d y,Finset.mem_image.mpr ⟨y,hy,rfl⟩,push_pull hd z y⟩
    · intro hy
      obtain ⟨x,hx,e⟩ := Finset.mem_image.mp hy
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
      have h : t = y := (push_pull hd z t).symm.trans e
      exact h ▸ ht
  exact ⟨T,Finset.card_image_of_injective _ (pull_inj hd z),eq⟩

/-- Retain one row half-difference from each sign class. This is
independent of the later stabilizer of a *column* address. -/
theorem small_pair (S : Finset K) (hs : S.card = 2) :
    ∃ z : K, ∃ u ∈ sectionSteps, S = shortPair z u := by
  obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp hs
  let z : K := 6*(x+y)
  let d : K := 6*(x-y)
  have pair : ∀ x y : K, 6*(x+y)+6*(x-y) = x ∧ 6*(x+y)-6*(x-y) = y := by
    decide
  have ex : z+d = x := (pair x y).1
  have ey : z-d = y := (pair x y).2
  have nz : d ≠ 0 := mul_ne_zero (by decide) (sub_ne_zero.mpr ne)
  have section_exists : ∀ d : K, d ≠ 0 → d ∈ sectionSteps ∨ -d ∈ sectionSteps := by
    decide
  rcases section_exists d nz with h | h
  · exact ⟨z,d,h,by rw [shortPair,ex,ey]⟩
  · refine ⟨z,-d,h,?_⟩
    rw [shortPair,← sub_eq_add_neg,sub_neg_eq_add,ex,ey,Finset.pair_comm]

theorem row_parameters {U : Shore} (hu : U.card = 7) (five : majority U = 5) :
    ∃ α : Fin 2, ∃ z : K, ∃ u ∈ sectionSteps, ∃ r : Fin 462,
      keys U α = mount z u (longSet r) ∧ keys U (opp α) = shortPair z u := by
  obtain ⟨α,ha,hb⟩ := pick_bit U 5 2 hu five
  obtain ⟨z,u,us,sh⟩ := small_pair _ hb
  obtain ⟨S,hs,h⟩ := normalize_keys (keys U α) z u ((section_steps u).mp us).1
  obtain ⟨r,hr⟩ := long_covers (hs.trans ha)
  exact ⟨α,z,u,us,r,by rw [hr]; exact h,sh⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
