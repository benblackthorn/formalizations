module

public import Cyc22DigitsLabelCentralFlatQuadSevenIntegral

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Low

variable {q : C22ProjectiveRoot} {x : ℂ}

/-- Uniform exponent coefficients on the whole eleven-point axis. -/
@[expose] def flat : CoeffRow := fun _ => 1

theorem flat_mass : massAt flat = 11 := by
  rw [massAt,pair_eval]
  simp [flat,ZMod.card]

theorem flat_price (q : C22ProjectiveRoot) : priceAt q 1 flat = 0 := by
  rw [priceAt,pair_eval]
  simpa [flat] using (capWave_sum q (by decide : (1:F) ≠ 0))

/-- An integral price cannot equal the odd integer 1331 divided by two.
The comparison first balances the masses, then tests slots zero and one. -/
theorem odd_price (hx : Whole q x) : (11:ℂ)^3 ≠ 2*x := by
  intro he
  obtain ⟨a,ha⟩ := hx
  let w := multiple 2 a - multiple 1331 (atom 0)
  have hp : priceAt q 1 w = 0 := by
    dsimp only [w]
    rw [map_sub,price_multiple,price_multiple,ha,atom_price,capWave_zero]
    norm_num
    rw [← he]
    norm_num
  have hm : massAt (multiple 11 w) = massAt (multiple (massAt w) flat) := by
    rw [mass_multiple,mass_multiple,flat_mass,mul_comm]
  have haz : multiple 11 w = multiple (massAt w) flat := by
    apply (price_exact q (by decide : (1:F) ≠ 0) hm).mp
    rw [price_multiple,price_multiple,hp,flat_price,mul_zero,mul_zero]
  have h0 := congrFun haz 0
  have h1 := congrFun haz 1
  simp [w,multiple,flat,atom] at h0 h1
  omega

/-- Geometric prefixes use only products and sums of the original phases. -/
@[expose] def prefixPrice (q : C22ProjectiveRoot) (z : F) (n : ℕ) :=
  ∑ i ∈ Finset.range n, capWave q ((i:F)*z)

theorem prefix_cancel (q : C22ProjectiveRoot) (z : F) (n : ℕ) :
    prefixPrice q z n * (1 - capWave q z) = 1 - capWave q ((n:F)*z) := by
  induction n with
  | zero => simp [prefixPrice,capWave_zero]
  | succ n ih =>
    rw [show prefixPrice q z (n+1) = prefixPrice q z n + capWave q ((n:F)*z)
          from Finset.sum_range_succ _ _,add_mul,ih,Nat.cast_succ,add_mul,one_mul,capWave_add]
    ring

theorem prefix_whole (q : C22ProjectiveRoot) (z : F) (n : ℕ) :
    Whole q (prefixPrice q z n) :=
  Whole.sum _ _ fun _ _ => Whole.wave _ _

theorem geometric_price (q : C22ProjectiveRoot) {z : F} (hz : z ≠ 0) :
    ∃ a, Whole q a ∧ a * (1 - capWave q z) = 11 := by
  refine ⟨∑ v : F, prefixPrice q z v.val,Whole.sum _ _ (fun _ _ => prefix_whole _ _ _),?_⟩
  rw [Finset.sum_mul]
  simp only [prefix_cancel,ZMod.natCast_zmod_val]
  rw [Finset.sum_sub_distrib,capWave_sum q hz,sub_zero,Finset.sum_const,Finset.card_univ,ZMod.card]
  norm_num

/-- Clear a difference of two *distinct* phases at integral cost 11. -/
theorem clear_price (q : C22ProjectiveRoot) {r s : F} (h : r ≠ s) :
    ∃ a, Whole q a ∧ a * (capWave q r - capWave q s) = 11 := by
  obtain ⟨a,ha,e⟩ := geometric_price q (sub_ne_zero.mpr h.symm)
  refine ⟨a*capWave q (-r),ha.mul (Whole.wave _ _),?_⟩
  rw [mul_assoc,mul_sub,← capWave_add,← capWave_add,neg_add_cancel,capWave_zero,
    show -r+s=s-r by ring,e]

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
