module

public import Cyc22EraseSplitToneCross

import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- Compare with a single translated tone at 1. Its determinant
   vanishes at every order, so only the first deviation remains.
   All cross coefficients are carried through before cancellation. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
open scoped BigOperators Classical
open Dyad
open Trace
open Quartic

variable {P N Y : Finset F} {a b c : F}

theorem deviation (sz : Y.card=4) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (k : ℕ) (ks : k=3 ∨ k=4 ∨ k=5) (d : F) (nz : d ≠ 0) (u v : F)
    (law : ∀ y ∈ Y, ∀ z ∈ Y,
      d*(u-v)*(skew k a b c y - skew k a b c z)=0) :
    u=v := by
  by_contra ne
  refine not_flat sz ab ac bc ks ?_
  intro y hy z hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp (law y hy z hz)).resolve_left
    (mul_ne_zero nz (sub_ne_zero.mpr ne)))

theorem unit_mass (i : ℕ) : mass {1} i = 1 := by simp [mass]

theorem third (sz : Y.card=4) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : Blank P Y a b c) :
    mass P 1 * mass P 3 = mass P 2 * mass P 2 := by
  refine deviation sz ab ac bc 3 (by decide) 4 (by decide) _ _ ?_
  intro y hy z hz
  rw [← cross]
  calc
    _ = detMass P 4 a b c y z - (mass P 2*mass P 2)*detMass {1} 4 a b c y z := by
      rw [det4,det4]
      simp only [unit_mass]
      ring
    _ = _ := by rw [single_tone,all 4 (by decide) (by decide) y hy z hz,mul_zero,sub_zero]

theorem fourth (sz : Y.card=4) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : Blank P Y a b c) :
    mass P 1 * mass P 4 = mass P 2 * mass P 3 := by
  refine deviation sz ab ac bc 4 (by decide) 5 (by decide) _ _ ?_
  intro y hy z hz
  rw [← cross]
  calc
    _ = detMass P 5 a b c y z - (mass P 2*mass P 3)*detMass {1} 5 a b c y z := by
      rw [det5,det5]
      simp only [unit_mass]
      ring
    _ = _ := by rw [single_tone,all 5 (by decide) (by decide) y hy z hz,mul_zero,sub_zero]

theorem fifth (sz : Y.card=4) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : Blank P Y a b c) (middle : mass P 2*mass P 4 = mass P 3*mass P 3) :
    mass P 1 * mass P 5 = mass P 2 * mass P 4 := by
  refine deviation sz ab ac bc 5 (by decide) 6 (by decide) _ _ ?_
  intro y hy z hz
  rw [← cross]
  calc
    _ = detMass P 6 a b c y z - (mass P 2*mass P 4)*detMass {1} 6 a b c y z +
        20*(mass P 2*mass P 4 - mass P 3*mass P 3)*block 3 3 a b c y z := by
      rw [det6,det6]
      simp only [unit_mass]
      ring
    _ = _ := by
      rw [single_tone,all 6 (by decide) (by decide) y hy z hz,middle,sub_self]
      ring

theorem no_first (pair : Halves P N) (sz : Y.card=4)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : Blank P Y a b c) (nz : mass P 1 ≠ 0) : False := by
  have d3 := third sz ab ac bc all
  have d4 := fourth sz ab ac bc all
  have middle : mass P 2*mass P 4 = mass P 3*mass P 3 := by
    apply mul_left_cancel₀ nz
    calc
      _ = mass P 2*(mass P 1*mass P 4) := by ring
      _ = mass P 2*mass P 2*mass P 3 := by rw [d4]; ring
      _ = _ := by rw [← d3]; ring
  have d5 := fifth sz ab ac bc all middle
  refine no_step pair (mass P 2/mass P 1) ?_
  intro k hk
  apply mul_left_cancel₀ nz
  rw [← mul_assoc,mul_comm (mass P 1) (mass P 2/mass P 1),div_mul_cancel₀ _ nz]
  have cut : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by
    exact (show ∀ i : Fin 4, i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by decide)
      ⟨k,hk⟩
  rcases cut with rfl|rfl|rfl|rfl
  · exact mul_comm _ _
  · exact d3
  · exact d4
  · exact d5

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
end
