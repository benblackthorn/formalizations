module

public import Cyc22DigitsLabelCentralFlatLift

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C2pNewton
open C22Digits
open C22Digits.Center (Sides survives)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The minority polynomial must be nonzero. This is a single
leading relation, not the codimension-two pencil used for the cap. -/
abbrev SignedTail (C D : Keys) (a b : ℕ) : Prop :=
  ∃ P Q : Polynomial F,
    P.degree < (a : WithBot ℕ) ∧ Q.degree < (b : WithBot ℕ) ∧
    (∀ x ∈ C, P.eval x = -Q.eval x) ∧ (∀ x ∈ D, P.eval x = Q.eval x) ∧ Q ≠ 0

theorem swap_tail {C D : Keys} {a b : ℕ}
    (h : SignedTail C D a b) : SignedTail D C a b := by
  obtain ⟨P,Q,hp,hq,he,ho,hn⟩ := h
  refine ⟨P,-Q,hp,?_,?_,?_,neg_ne_zero.mpr hn⟩
  · rw [Polynomial.degree_neg]
    exact hq
  · simpa only [Polynomial.eval_neg,neg_neg] using ho
  · simpa only [Polynomial.eval_neg] using he

theorem tail_original {q : C22ProjectiveRoot} {U V : Shore}
    (S : Split (p := 11) U) (hu : U.card = 11) (hv : V.card = 11)
    (hr : (c22OrderedFourierMinor q U V).rank < U.card)
    (hc : max S.a S.b ≤ (keys V 0 ∪ keys V 1).card) :
    SignedTail (keys V 0) (keys V 1) (max S.a S.b) (min S.a S.b) := by
  obtain ⟨c,h,hn⟩ := leading_relation S hu hv hr
  have he (x : F) (hx : x ∈ keys V 0) :
      (Tie.evenPoly S c).eval x = -(Tie.oddPoly S c).eval x := by
    have hl := Tie.at_key V S c hu.le h 0 x hx
    rw [show (0 : Fin 2).val = 0 from rfl,pow_zero,mul_one] at hl
    exact eq_neg_of_add_eq_zero_left hl
  have ho (x : F) (hx : x ∈ keys V 1) :
      (Tie.evenPoly S c).eval x = (Tie.oddPoly S c).eval x := by
    have hl := Tie.at_key V S c hu.le h 1 x hx
    rw [show (1 : Fin 2).val = 1 from rfl,pow_one,mul_neg_one,
      ← sub_eq_add_neg,sub_eq_zero] at hl
    exact hl
  have ha := Tie.small (fun i : Fin S.a => c (Sum.inl i))
  have hb := Tie.small (fun i : Fin S.b => c (Sum.inr i))
  rcases le_total S.b S.a with hba|hab
  · rw [max_eq_left hba] at hc ⊢
    rw [min_eq_right hba]
    exact ⟨Tie.evenPoly S c,Tie.oddPoly S c,ha,hb,he,ho,
      survives (ha.trans_le (WithBot.coe_le_coe.mpr hc)) he ho hn⟩
  · rw [max_eq_right hab] at hc ⊢
    rw [min_eq_left hab]
    have he' := fun x hx => (neg_eq_iff_eq_neg.mpr (he x hx)).symm
    have ho' := fun x hx => (ho x hx).symm
    exact ⟨Tie.oddPoly S c,Tie.evenPoly S c,hb,ha,he',ho',
      survives (hb.trans_le (WithBot.coe_le_coe.mpr hc)) he' ho'
        (fun h' => hn ⟨h'.2,h'.1⟩)⟩

/-- No row- or column-stabilizer choice. Either placement of
the two column layers can be specified by the caller. -/
theorem signed_tail {q : C22ProjectiveRoot} {U V : Shore} {C D : Keys}
    (hu : U.card = 11) (hv : V.card = 11) (hc : Sides V C D)
    (hf : Fits (U,V)) (hr : (c22OrderedFourierMinor q U V).rank < U.card) :
    SignedTail C D (majority U) (bandMinority U) := by
  let S := splitMask (p := 11) U
  have ha : max S.a S.b = majority U := split_majority S
  have hb : min S.a S.b = bandMinority U := by
    rw [(Tie.sizes S).1,(Tie.sizes S).2,Tie.smaller]
  have hle : max S.a S.b ≤ (keys V 0 ∪ keys V 1).card := by
    have hs := key_sizes V
    have h : majority U + doubles V ≤ V.card := hf.1
    omega
  have hp := tail_original S hu hv hr hle
  rw [ha,hb] at hp
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hp
  · exact swap_tail hp

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
