module

public import Cyc22DigitsLabelCentralPencil

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {U V : Shore} (S : Split (p := 11) U)
variable (hu : U.card = 11) (hk : (leading V S).rank ≤ 9)

include hu hk in
theorem selected {n : ℕ} (t : Fin n → Fin S.a ⊕ Fin S.b) (k : ℕ) :
    ∃ c : Fin S.a ⊕ Fin S.b → F,
      (∀ x ∈ keys V 0, (Tie.evenPoly S c).eval x = -(Tie.oddPoly S c).eval x) ∧
      (∀ x ∈ keys V 1, (Tie.evenPoly S c).eval x = (Tie.oddPoly S c).eval x) ∧
      ¬(Tie.evenPoly S c = 0 ∧ Tie.oddPoly S c = 0) ∧
      (Tie.poly (fun i => c (t i))).coeff k = 0 := by
  have hn : Fintype.card (Fin S.a ⊕ Fin S.b) = 11 := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,S.card,hu]
  obtain ⟨c,hc,h,hk'⟩ := cut (leading V S) hn hk (selector t k)
  refine ⟨c,?_,?_,?_,hk'⟩
  · intro x hx
    have he := Tie.at_key V S c hu.le h 0 x hx
    rw [show (0 : Fin 2).val = 0 from rfl,pow_zero,mul_one] at he
    exact eq_neg_of_add_eq_zero_left he
  · intro x hx
    have he := Tie.at_key V S c hu.le h 1 x hx
    rw [show (1 : Fin 2).val = 1 from rfl,pow_one,mul_neg_one,
      ← sub_eq_add_neg,sub_eq_zero] at he
    exact he
  · rintro ⟨he,ho⟩
    have hs := (S.card.trans hu).le
    apply hc
    funext i
    cases i with
    | inl j =>
      exact Tie.recover (Nat.le_of_add_right_le hs) (c := fun k => c (Sum.inl k)) he j
    | inr j =>
      exact Tie.recover (Nat.le_of_add_left_le hs) (c := fun k => c (Sum.inr k)) ho j

include hu hk in
theorem oriented (hq : max S.a S.b ≤ (keys V 0 ∪ keys V 1).card) :
    Pencil (keys V 0) (keys V 1) (max S.a S.b) (min S.a S.b) := by
  intro k
  rcases le_total S.b S.a with h|h
  · rw [max_eq_left h] at hq ⊢
    rw [min_eq_right h]
    obtain ⟨c,he,ho,hn,hd⟩ := selected S hu hk (n := S.b) Sum.inr k
    have hp := Tie.small (fun i : Fin S.a => c (Sum.inl i))
    have ht := Tie.small (fun i : Fin S.b => c (Sum.inr i))
    exact ⟨Tie.evenPoly S c,Tie.oddPoly S c,hp,ht,he,ho,
      survives (hp.trans_le (WithBot.coe_le_coe.mpr hq)) he ho hn,hd⟩
  · rw [max_eq_right h] at hq ⊢
    rw [min_eq_left h]
    obtain ⟨c,he,ho,hn,hd⟩ := selected S hu hk (n := S.a) Sum.inl k
    have hp := Tie.small (fun i : Fin S.b => c (Sum.inr i))
    have ht := Tie.small (fun i : Fin S.a => c (Sum.inl i))
    have he' := fun x hx => (neg_eq_iff_eq_neg.mpr (he x hx)).symm
    have ho' := fun x hx => (ho x hx).symm
    exact ⟨Tie.oddPoly S c,Tie.evenPoly S c,hp,ht,he',ho',
      survives (hp.trans_le (WithBot.coe_le_coe.mpr hq)) he' ho'
        (fun h' => hn ⟨h'.2,h'.1⟩),hd⟩

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
