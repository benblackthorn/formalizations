module

public import Cyc22DigitsLabelCentralFlatQuadUnwind

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open TripleJets
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

theorem low_zero_of_mass_price (q : C22ProjectiveRoot) {a : CoeffRow}
    (hm : massAt a = 0) (hp : priceAt q 1 a = 0) : a = 0 :=
  (price_exact q one_ne_zero (a := a) (b := 0) (hm.trans (map_zero _).symm)).mp
    (hp.trans (map_zero _).symm)

theorem dash_price (q : C22ProjectiveRoot) :
    priceAt q 1 dash = capWave q 1 - 1 := by
  simp only [dash,priceAt,map_sub,pair_spot,one_mul,capWave_zero]

theorem dash_live (q : C22ProjectiveRoot) : priceAt q 1 dash ≠ 0 := by
  intro h
  exact (by decide : dash 1 ≠ 0) (congrFun (low_zero_of_mass_price q dash_mass h) 1)

theorem jet_tail (a b : CoeffRow) (hn : n < 10) (hb : jet b 0 = 0) :
    jet (conv a b) (n+1) = ∑ i ∈ Finset.range (n+1), jet a i * jet b (n-i+1) := by
  rw [jet_prod _ _ (show n+1 ≤ 10 by omega),Finset.sum_range_succ,
    Nat.sub_self,hb,mul_zero,add_zero]
  exact Finset.sum_congr rfl fun i hi => by
    have hi' := Finset.mem_range.mp hi
    rw [show n + 1 - i = n - i + 1 by omega]

/-- Complex vanishing on the same root gives nine usable
derivatives and a zero constant term. No D^11 coefficient
is reduced as if its denominator were a unit. -/
theorem jet_annul (hp : priceAt q 1 a = 0) (hn : n < 10) : jet a n = 0 := by
  have he : conv a dash = 0 := by
    apply low_zero_of_mass_price q
    · rw [mass_conv,dash_mass,mul_zero]
    rw [price_conv,hp,zero_mul]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hz := jet_tail a dash hn dash_zero
    rw [he,Finset.sum_range_succ,Nat.sub_self,zero_add,dash_one,mul_one] at hz
    have h₀ : (∑ i ∈ Finset.range n, jet a i * jet dash (n-i+1)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hi' := Finset.mem_range.mp hi
        rw [ih i hi' (hi'.trans hn),zero_mul]
    rw [h₀,zero_add] at hz
    rw [← hz]
    simp only [jet,sample,map_zero,zero_div]

theorem jet_same (h : priceAt q 1 a = priceAt q 1 b) (hn : n < 10) :
    jet a n = jet b n := by
  have he := jet_annul (a := a-b) (q := q) (by rw [map_sub,h,sub_self]) hn
  exact sub_eq_zero.mp ((jet_sub a b n).symm.trans he)

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
