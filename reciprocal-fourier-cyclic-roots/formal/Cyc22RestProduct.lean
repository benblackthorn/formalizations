module

public import Cyc22RestHigh

/-! Factor identities at arbitrary character scale and base point. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide
  renaming chi_zero → w_zero

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide
  renaming evenWave → pair

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide
  renaming chi → w

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable (q : C22ProjectiveRoot) (u : F)

theorem cubic (z : ℂ) :
    z^3-sum3 q u*z^2+sum3 q (-u)*z-1 =
      (z-w q u 1)*(z-w q u 2)*(z-w q u (-3)) := by
  have hs : sum3 q (-u) =
      w q u 1*w q u 2 + w q u 2*w q u (-3) + w q u (-3)*w q u 1 := by
    simp only [sum3, w_neg, neg_neg, w_mul]
    rw [show (1 : F)+2 = 3 by ring, show (2 : F) + -3 = -1 by ring,
      show (-3 : F)+1 = -2 by ring]
    ring
  have hp : w q u 1*w q u 2*w q u (-3) = 1 := by
    rw [w_mul, w_mul, show (1 : F)+2 + -3 = 0 by ring, w_zero]
  calc
    _ = z^3-sum3 q u*z^2+sum3 q (-u)*z - w q u 1*w q u 2*w q u (-3) := by
      rw [hp]
    _ = _ := by rw [hs, sum3]; ring

theorem quadratic (z : ℂ) :
    z^2-pair q u 5*z+1 = (z-w q u 5)*(z-w q u (-5)) := by
  calc
    _ = z^2-pair q u 5*z+w q u 5*w q u (-5) := by rw [w_cancel]
    _ = _ := by unfold pair; ring

theorem product_zero {t : F} (ht : t ∈ plus) :
    product (sum3 q u) (sum3 q (-u)) (pair q u 5) (w q u t) = 0 := by
  unfold product
  rw [cubic, quadratic]
  rcases Finset.mem_union.mp ht with hp | hd
  · simp only [pole, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp only [sub_self, zero_mul, mul_zero]
  · simp only [doubled, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp only [sub_self, zero_mul, mul_zero]

theorem wave_power (r : F) (n : ℕ) : w q u r ^ n = w q u (r*(n : F)) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, mul_zero, w_zero]
  | succ n ih => rw [pow_succ, ih, w_mul, Nat.cast_succ, mul_add, mul_one]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed
