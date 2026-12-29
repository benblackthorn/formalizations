module

public import Cyc22PaleyBandEightEqualTriple
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Rank

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact atValue)

attribute [local instance] primeFact

namespace EqualLow

open BandSeven.Parity

variable {K : Type*} [Field K] [CharP K 2]

private theorem across {a b c x y z : F}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    a*x+b*y+c*z ≠ a*x+b*z+c*y ∧ a*x+b*y+c*z ≠ a*y+b*x+c*z ∧
    a*x+b*y+c*z ≠ a*z+b*y+c*x := by
  refine ⟨sub_ne_zero.mp ?_,sub_ne_zero.mp ?_,sub_ne_zero.mp ?_⟩
  · rw [show a*x+b*y+c*z-(a*x+b*z+c*y) = (b-c)*(y-z) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hbc) (sub_ne_zero.mpr hyz)
  · rw [show a*x+b*y+c*z-(a*y+b*x+c*z) = (a-b)*(x-y) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hxy)
  · rw [show a*x+b*y+c*z-(a*z+b*y+c*x) = (a-c)*(x-z) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr hxz)

/-- The left three slots count with multiplicity. At least one has odd
multiplicity, while no right slot has the same exponent. -/
private theorem odd_fibre {a b c d e f : F}
    (ha : a ≠ d ∧ a ≠ e ∧ a ≠ f)
    (hb : b ≠ e ∧ b ≠ f ∧ b ≠ d)
    (hc : c ≠ f ∧ c ≠ d ∧ c ≠ e)
    (he : ∀ t, deltaAt K t a + deltaAt K t b + deltaAt K t c =
      deltaAt K t d + deltaAt K t e + deltaAt K t f) : False := by
  by_cases h : a = b
  · have r := he c
    rw [h,twice_zero] at r
    simp [deltaAt,hc.1.symm,hc.2.1.symm,hc.2.2.symm] at r
  by_cases g : a = c
  · have r := he b
    rw [g,add_right_comm,twice_zero] at r
    simp [deltaAt,hb.1.symm,hb.2.1.symm,hb.2.2.symm] at r
  simpa [deltaAt,Ne.symm h,Ne.symm g,ha.1.symm,ha.2.1.symm,ha.2.2.symm] using he a

theorem three_detects (w : Wave K) {R S : Keys} (hr : R.card = 3) (hs : S.card = 3)
    (he : ∀ l, l ≠ 0 → Failure w R S l) : False := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hr
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hs
  apply odd_fibre (K := K) (across hab hac hbc hxy hxz hyz)
    (across hab hac hbc hyz hxy.symm hxz.symm)
    (across hab hac hbc hxz.symm hyz.symm hxy)
  apply probe_six w
  intro l
  by_cases h : l = 0
  · subst l
    simp only [tone,zero_mul]
  exact six_terms w _ _ _ _ _ _ _ hxy hxz hyz (he _ h)

theorem eight_detects (w : Wave K) {R S : Keys} (hr : R.card = 8) (hs : S.card = 8)
    (he : ∀ l, l ≠ 0 → Failure w R S l) : False := by
  have hc : (Sᶜ).card = 3 := by rw [Finset.card_compl,ZMod.card,hs]
  have hd : (Rᶜ).card = 3 := by rw [Finset.card_compl,ZMod.card,hr]
  apply three_detects w hc hd
  intro l hl
  have h := inverse_failure w (neg_ne_zero.mpr hl) (he _ (neg_ne_zero.mpr hl))
  rw [neg_neg] at h
  exact h

theorem zero_full_rank (q : C22ProjectiveRoot) {U V : Shore}
    (hu : U.card = 8) (hv : V.card = 8)
    (du : doubles U = 0) (dv : doubles V = 0) :
    (c22OrderedFourierMinor q U V).rank = 8 := by
  have hm := Matrix.rank_le_card_height (c22OrderedFourierMinor q U V)
  rw [Fintype.card_coe,hu] at hm
  by_contra h
  have hr : (c22OrderedFourierMinor q U V).rank < V.card := by omega
  let e : ↥V ≃ ↥U := Finset.equivOfCardEq (hv.trans hu.symm)
  obtain ⟨w,hw⟩ := has_binary_wave (AlgebraicClosure (ZMod 2))
  apply eight_detects w ((no_repeat du).1.trans hu) ((no_repeat dv).1.trans hv)
  intro l hl
  exact binary_failure w l e dv (det_at_binary e q hr w l (hw l hl))

end EqualLow

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
