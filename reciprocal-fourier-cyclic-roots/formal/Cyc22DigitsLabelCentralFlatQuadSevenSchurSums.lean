module

public import Cyc22DigitsLabelCentralFlatQuadSevenLabelJoin

import Mathlib.Algebra.BigOperators.Ring.Finset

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

namespace Exterior

variable {Y T D J : Keys} {q : C22ProjectiveRoot} {n : ℕ}

/-- The degree-n coefficient after the fixed three-position
Vandermonde factors cancel. No division by a variable occurs. -/
theorem anchored_single (f : Frame Y T D J) (w : Singular q Y T D J)
    {a b c r s u : F} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (rs : r ≠ s) (ru : r ≠ u) (su : s ≠ u)
    (e : J \ D = {a,b,c}) (g : D \ J = {r,s,u}) (hn : n ≤ 6) :
    (∑ x, strip D J x * (polish Y T D J ![a,b,c,x] ![r,s,u,x]).coeff n) = 0 := by
  obtain ⟨y,hy,ey⟩ := quartet f.y
  obtain ⟨t,ht,et⟩ := quartet f.t
  have iy : Indexed (slots y) Y := Eq.trans (slots_cover y) ey
  have it : Indexed (slots t) T := Eq.trans (slots_cover t) et
  have ha : a ∈ J \ D := by rw [e]; simp
  have hb : b ∈ J \ D := by rw [e]; simp
  have hc : c ∈ J \ D := by rw [e]; simp
  have hw := one_read f w iy it (complete_gate q hy (Low.total (J \ D)))
    (complete_back q ht (Low.total (D \ J))) ha hb hc g n hn
  rw [Polynomial.finsetSum_coeff] at hw
  apply mul_left_cancel₀ (mul_ne_zero (side3_ne ab ac bc) (side3_ne rs ru su))
  rw [mul_zero,Finset.mul_sum]
  refine Eq.trans ?_ hw
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [stripe_constant,rephased_pair f iy it,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
    (side3_read ab ac bc x).1,(side3_read rs ru su x).1]
  simp only [strip,root_product,e,g]
  ring

/-- Both variable orders are still present. The two Vandermondes
produce the same sign, hence a positive squared difference here. -/
theorem anchored_pair (f : Frame Y T D J) (w : Singular q Y T D J)
    {a b r s : F} (ab : a ≠ b) (rs : r ≠ s)
    (e : J \ D = {a,b}) (g : D \ J = {r,s}) (hn : n ≤ 6) :
    (∑ x, ∑ v, strip D J x * strip D J v * (x-v)^2 *
       (polish Y T D J ![a,b,x,v] ![r,s,x,v]).coeff n) = 0 := by
  obtain ⟨y,hy,ey⟩ := quartet f.y
  obtain ⟨t,ht,et⟩ := quartet f.t
  have iy : Indexed (slots y) Y := Eq.trans (slots_cover y) ey
  have it : Indexed (slots t) T := Eq.trans (slots_cover t) et
  have ha : a ∈ J \ D := by rw [e]; simp
  have hb : b ∈ J \ D := by rw [e]; simp
  have hw := two_read f w iy it (complete_gate q hy (Low.total (J \ D)))
    (complete_back q ht (Low.total (D \ J))) ha hb g n hn
  simp only [Polynomial.finsetSum_coeff] at hw
  apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr ab.symm) (sub_ne_zero.mpr rs.symm))
  rw [mul_zero,Finset.mul_sum]
  refine Eq.trans ?_ hw
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [stripe_constant,stripe_constant,rephased_pair f iy it,
    ← map_mul (Polynomial.C : F →+* Series) (mark D J x) (mark D J v),
    Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
    (side2_read ab x v).1,(side2_read rs x v).1]
  simp only [strip,root_product,e,g]
  ring

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
