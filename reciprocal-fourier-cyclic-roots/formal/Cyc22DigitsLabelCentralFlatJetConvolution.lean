module

public import Cyc22DigitsLabelCentralFlatStencil
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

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

/-- All products are convolutions on the *same* residue axis.
Coefficients are integers; this is not pointwise multiplication. -/
@[expose] def multiple (n : ℤ) (a : CoeffRow) : CoeffRow := fun i => n * a i

/-- Cyclic convolution of integer coefficient rows over the residue field. -/
@[expose] def conv (a b : CoeffRow) : CoeffRow :=
  ∑ i, ∑ j, multiple (a i*b j) (spot (i+j))

variable {R : Type*} [CommRing R]

theorem multiple_at (g : F → R) (n : ℤ) (a : CoeffRow) :
    pairWith g (multiple n a) = (n : R) * pairWith g a := by
  simp only [multiple,pair_eval,Int.cast_mul,Finset.mul_sum,mul_assoc]

theorem conv_at (g : F → R) (a b : CoeffRow) :
    pairWith g (conv a b) = ∑ i, ∑ j, (a i : R)*(b j : R) * g (i+j) := by
  simp only [conv,map_sum,multiple_at,pair_spot,Int.cast_mul]

theorem character_product (g : F → R) (hg : ∀ i j, g (i+j) = g i * g j)
    (a b : CoeffRow) : pairWith g (conv a b) = pairWith g a * pairWith g b := by
  rw [conv_at,pair_eval,pair_eval,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [hg]; ring)

theorem mass_conv (a b : CoeffRow) : massAt (conv a b) = massAt a * massAt b :=
  character_product (fun _ => 1) (fun _ _ => (one_mul _).symm) a b

theorem price_conv (q : C22ProjectiveRoot) (a b : CoeffRow) :
    priceAt q 1 (conv a b) = priceAt q 1 a * priceAt q 1 b :=
  character_product (fun i => capWave q (1*i)) (fun i j => by
    rw [mul_add,capWave_add]) a b

/-- Pairing of a coefficient row against the nth power of the residue. -/
abbrev sample (a : CoeffRow) (n : ℕ) := pairWith (fun i : F => i^n) a

private theorem swap_sums (n : ℕ) (f : F → F → ℕ → F) :
    (∑ i, ∑ j, ∑ k ∈ Finset.range (n+1), f i j k) =
      ∑ k ∈ Finset.range (n+1), ∑ i, ∑ j, f i j k := by
  calc
    _ = ∑ i, ∑ k ∈ Finset.range (n+1), ∑ j, f i j k :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

theorem sample_conv (a b : CoeffRow) (n : ℕ) :
    sample (conv a b) n =
      ∑ k ∈ Finset.range (n+1), sample a k * sample b (n-k) * n.choose k := by
  unfold sample
  rw [conv_at]
  simp only [add_pow,Finset.mul_sum]
  rw [swap_sums]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pair_eval,pair_eval,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
