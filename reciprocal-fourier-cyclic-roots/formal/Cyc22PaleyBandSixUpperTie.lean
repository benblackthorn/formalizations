module

public import Cyc22PaleyBandSixUpperSingles
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

variable {q : C22ProjectiveRoot} {U V : Shore}

theorem tone_sum (k : F) {d : F} (hd : d ≠ 0) {T : Keys} (ht : T.card = 3) :
    (∑ x ∈ tone k d T, x) = ((∑ x ∈ T, x) - 3*k)*d := by
  have hi : Function.Injective (fun x : F => (x-k)*d) := by
    intro x y h
    simpa only [sub_add_cancel] using congrArg (fun t => t+k) (mul_right_cancel₀ hd h)
  rw [tone,Finset.sum_image hi.injOn,← Finset.sum_mul,Finset.sum_sub_distrib,
    Finset.sum_const,ht,nsmul_eq_mul]
  ring

/-- In the tied column chamber the common centring is fixed.
Any nonzero scale is allowed, but its inverse must be used on the rows. -/
theorem chamber_five_three (h : (U,V) ∈ live q) (m : majority U = 5)
    (n : majority V = 3) :
    ∃ (s k : F) (b : Bool), ∀ d : F, d ≠ 0 →
      ∃ M P N : Keys, U = facing (arcs s d M) {s} b ∧ V = pack (arcs k d⁻¹ P) (arcs k d⁻¹ N) ∧
      M.card = 5 ∧ P.card = 3 ∧ N.card = 3 ∧ Disjoint P N ∧
      ((∑ x ∈ P, x) + (∑ x ∈ N, x) = 0) ∧ H5 M P N ∧
        ∃ A B, ChannelsAt q M {0} P N A B := by
  obtain ⟨R,L,T,H,b,c,A,B,hu,hv,hr,hl,ht,hp,hn,hs,hd,hc,g⟩ := orient_five h m
  obtain ⟨s,rfl⟩ := Finset.card_eq_one.mp hl
  have he : T.card = 3 := ht.trans n
  have hf : H.card = 3 := by omega
  have e := hc he
  subst c
  let k := 2*((∑ x ∈ T, x)+(∑ x ∈ H, x))
  refine ⟨s,k,b,?_⟩
  intro d h₀
  have hw := move s k h₀ g
  rw [show peel s d {s} = ({0} : Keys) by simp [peel]] at hw
  refine ⟨peel s d R,tone k d T,tone k d H,?_,?_,(peel_size s h₀ R).trans hr,
    (tone_size k h₀ T).trans he,(tone_size k h₀ H).trans hf,tone_separate k h₀ hd,?_,
    single g hr hp hn hd k h₀,_,_,hw⟩
  · rw [undo s h₀,hu]
  · rw [untone k h₀,untone k h₀]
    exact hv
  · rw [tone_sum k h₀ he,tone_sum k h₀ hf,← add_mul]
    let a := ∑ x ∈ T, x
    let t := ∑ x ∈ H, x
    change (a-3*(2*(a+t))+(t-3*(2*(a+t))))*d = 0
    rw [show a-3*(2*(a+t))+(t-3*(2*(a+t))) = (1-12)*(a+t) by ring,
      show (1:F)-12 = 0 by decide,zero_mul,zero_mul]

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
