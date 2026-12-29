module

public import Cyc22PaleyBandSixUpperRemainder
public import Cyc22PaleyBandSixUpperFifth
public import Cyc22PaleyBandSixUpperUniversal1
public import Cyc22PaleyBandSixUpperCentred3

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

namespace Reduce

variable {M P N : Keys} {A B C D m a b c : F} {f g : Tape}

theorem centre_conditions (p : Three P (A+C) (B+D)) (n : Three N (A-C) (B-D))
    (h : C ≠ 0) (t : FourLaw P N m a b c f g) :
    m = 0 ∧ (D = 0 ∨ a = 1) ∧ (b = 0 ∨ A = 0) := by
  have e₁ := (Universal.grade1 p n t).2
  have hm := (mul_eq_zero.mp ((mul_eq_zero.mp e₁).resolve_right h)).resolve_left
    (by decide : (3:F) ≠ 0)
  subst m
  have e₂ := (Centred.grade2 p n t).2
  have e₃ := (Centred.grade3 p n t).2
  have he : 5*(a-1)*D = 0 := by
    calc
      _ = -5*D+5*a*D := by ring
      _ = 0 := e₂
  refine ⟨rfl,?_,?_⟩
  · rcases mul_eq_zero.mp he with ht|ht
    · exact .inr (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (by decide : (5:F) ≠ 0)))
    · exact .inl ht
  · rcases mul_eq_zero.mp ((mul_eq_zero.mp e₃).resolve_right h) with ht|ht
    · exact .inl ((mul_eq_zero.mp ht).resolve_left (by decide : (3:F) ≠ 0))
    · exact .inr ht

theorem open_pair (p : Three P (A+C) (B+D)) (n : Three N (A-C) (B-D))
    (hm : M.card = 4) (x : Quartic M m a b c)
    (hc : C ≠ 0) (hd : D ≠ 0) (t : FourLaw P N m a b c f g) :
    Quartic M 0 1 0 9 := by
  obtain ⟨rfl,h₁,h₂⟩ := centre_conditions p n hc t
  have ha := h₁.resolve_left hd
  subst a
  rcases centre_split hm x with ⟨rfl,rfl⟩|⟨hb,rfl⟩
  · exact x
  · have he := h₂.resolve_left hb
    subst A
    rw [zero_add] at p
    rw [zero_sub] at n
    exact (hb (fifth_cut p n t)).elim

theorem zero_product (p : Three P (A+C) (B+D)) (n : Three N (A-C) (B-D))
    (x : Quartic M m a b c) (h : P ≠ N)
    (hc : C ≠ 0) (hd : D = 0) (t : FourLaw P N m a b c f g) :
    Quartic M 0 a 0 c ∧ (∃ i, P = fourTriple 0 i) ∧ ∃ j, N = fourTriple 0 j := by
  obtain ⟨rfl,_,h₂⟩ := centre_conditions p n hc t
  subst D
  rw [add_zero] at p
  rw [sub_zero] at n
  have e := product_unique p n h
  subst B
  have ha : A ≠ 0 := by
    intro he
    apply axial_sum p n
    rw [he]
    ring
  have hb := h₂.resolve_right ha
  subst b
  obtain ⟨i,_,hi⟩ := symmetric p
  obtain ⟨j,_,hj⟩ := symmetric n
  exact ⟨x,⟨i,hi⟩,⟨j,hj⟩⟩

end Reduce

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
