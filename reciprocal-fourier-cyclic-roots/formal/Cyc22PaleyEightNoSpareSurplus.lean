module

public import Cyc22PaleyEightNoSpareParity

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

variable {q : C22ProjectiveRoot} {a b c : F} {y : CentralFold.TripleJets.Labels}

theorem negative_clean {y : CentralFold.TripleJets.Labels} (hy : Clean y) : Clean (-y) := by
  simpa only [Clean,Pi.neg_apply,ne_eq,neg_inj] using hy

/-- At a fixed character, track integral combinations of monomials
whose total integer coefficient is zero, with a common multiplier x. -/
abbrev Cost (q : C22ProjectiveRoot) (x w : ℂ) :=
  ∃ a : CoeffRow, massAt a = 0 ∧ w = x * priceAt q 1 a

theorem obstruction (hy : Clean y) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {x z : ℂ} (hx : x ≠ 0) (hz : x = 2*z)
    (k : Cost q x (11*priceAt q 1 (orbit y a b c)*z)) : False := by
  obtain ⟨s,hm,hs⟩ := k
  have e : priceAt q 1 (multiple 11 (orbit y a b c)) = priceAt q 1 (multiple 2 s) := by
    rw [price_multiple,price_multiple]
    norm_num only [Int.cast_ofNat]
    apply mul_left_cancel₀ hx
    linear_combination 2*hs + 11*priceAt q 1 (orbit y a b c)*hz
  have f : multiple 11 (orbit y a b c) = multiple 2 s := by
    refine (price_exact q (by decide : (1:F) ≠ 0) ?_).mp e
    rw [mass_multiple,mass_multiple,orbit_mass,hm,mul_zero,mul_zero]
  have u := congrArg (pairWith (selectPositive y a b c)) f
  rw [multiple_at,multiple_at,odd_minor hy hab hac hbc] at u
  norm_num only [Int.cast_ofNat] at u
  omega

variable {x z : ℂ}

theorem Cost.turn (h : Cost q x z) (t : F) : Cost q x (z * capWave q t) := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨conv a (spot t),by rw [mass_conv,ha,zero_mul],?_⟩
  have hi : priceAt q 1 (spot t) = capWave q t := by rw [priceAt,pair_spot,one_mul]
  rw [price_conv,hi,mul_assoc]

theorem cost_sum (q : C22ProjectiveRoot) (x : ℂ) (E : Keys) (f : F → ℂ)
    (h : ∀ i ∈ E, Cost q x (f i)) : Cost q x (∑ i ∈ E, f i) := by
  induction E using Finset.induction_on with
  | empty => exact ⟨0,map_zero _,by rw [Finset.sum_empty,map_zero,mul_zero]⟩
  | @insert i E hi ih =>
    obtain ⟨a,ha,ea⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨b,hb,eb⟩ := ih fun t ht => h t (Finset.mem_insert.mpr (Or.inr ht))
    exact ⟨a+b,by rw [map_add,ha,hb,add_zero],
      by rw [Finset.sum_insert hi,ea,eb,map_add,mul_add]⟩

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
