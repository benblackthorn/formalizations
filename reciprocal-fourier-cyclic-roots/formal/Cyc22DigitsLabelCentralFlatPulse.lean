module

public import Cyc22CapPhysical
public import Cyc22PrimeSignDigits
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton
  (F primeFact signedWord spectrum digit_eval atValue vanish_at_one)
attribute [local instance] primeFact

/-- Unlike a balanced five-against-five word, the two colour
cardinalities here are unequal and each is strictly below eleven.
The argument allows t = 0 and keeps every repeated monomial. -/
theorem mixed_character {w : ℂ} (hw : IsPrimitiveRoot w 11) {C D : Keys}
    (hc : C.card < 11) (hd : D.card < 11) (hne : C.card ≠ D.card) (t : F) :
    spectrum w C D t ≠ 0 := by
  intro hz
  have hv : atValue w (signedWord C D t) = 0 := by
    rw [signedWord,map_sub,digit_eval,digit_eval]
    exact hz
  have h := vanish_at_one hw hv
  have he : (C.card : F) = (D.card : F) := by
    simpa only [signedWord,map_sub,digit_eval,one_pow,Finset.sum_const,nsmul_one,
      sub_eq_zero] using h
  have hk := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt hc,ZMod.val_natCast_of_lt hd] at hk
  exact hne hk

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}

/-- The probe frequency origin is zero. At the coincident key
y = x, the right factor is simply the integer colour difference. -/
theorem missing_probe {x y : F} (hx : x ∉ X)
    (ha : Disjoint C D) (hu : C ∪ D = Finset.univ)
    (v : ChannelsAt q X {y} C D A B) :
    B y * spectrum (c22ActualCRTPrimeRoot q) C D (y-x) = 0 := by
  have hc : (∑ r ∈ C, probe q A 0 x r) = -(∑ r ∈ C, probe q B 0 x r) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have h := v.plus r hr
    rw [ft_add,Pi.add_apply] at h
    rw [probe,probe,eq_neg_of_add_eq_zero_left h,neg_mul]
  have hd : (∑ r ∈ D, probe q A 0 x r) = ∑ r ∈ D, probe q B 0 x r := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have h := v.minus r hr
    rw [ft_sub,Pi.sub_apply] at h
    rw [probe,probe,sub_eq_zero.mp h]
  have hz := probe_zero q v.left 0 hx
  rw [← hu,Finset.sum_union ha,hc,hd] at hz
  have he := probe_spectrum q v.right 0 x C D
  have hrc : recentre 0 C = C := by simp [recentre]
  have hrd : recentre 0 D = D := by simp [recentre]
  rw [hrc,hrd,zero_mul,capWave_zero,mul_one] at he
  rw [← he,sub_eq_zero]
  exact neg_inj.mp (eq_neg_of_add_eq_zero_left hz)

theorem one_pulse (hx : X.card = 10) (hy : Y.card = 1)
    (hc : C.card < 11) (hd : D.card < 11)
    (ha : Disjoint C D) (hu : C ∪ D = Finset.univ)
    (v : ChannelsAt q X Y C D A B) : False := by
  obtain ⟨y,rfl⟩ := Finset.card_eq_one.mp hy
  have hmiss : (Xᶜ).card = 1 := by rw [Finset.card_compl,ZMod.card,hx]
  obtain ⟨x,hx'⟩ := Finset.card_pos.mp (show 0 < (Xᶜ).card by omega)
  have hne : C.card ≠ D.card := by
    have he := Finset.card_union_of_disjoint ha
    rw [hu,Finset.card_univ,ZMod.card] at he
    omega
  have hz := missing_probe (Finset.mem_compl.mp hx') ha hu v
  have hb := (mul_eq_zero.mp hz).resolve_right
    (mixed_character (c22ActualCRTPrimeRoot_isPrimitiveRoot q) hc hd hne (y-x))
  have he : B = 0 := by
    funext i
    change B i = 0
    by_contra hn
    exact hn ((Finset.mem_singleton.mp (v.right i hn)).symm ▸ hb)
  have hs : max X.card ({y} : Keys).card ≤ (C ∪ D).card := by
    rw [hx,Finset.card_singleton,hu,Finset.card_univ,ZMod.card]; decide
  exact v.nontrivial (zero_if_one_slice v.left v.right v.plus v.minus hs (.inr he))

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
