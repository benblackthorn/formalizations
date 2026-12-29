module

public import Cyc22PaleySevenFiveScale

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → ends

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

/-- A two-term minority and the ordered five-position majority,
after pulling the actual coefficients into normalized coordinates. -/
structure Line (q : C22ProjectiveRoot) (g : F) (R : Keys) where
  /-- Signal supplying the weights in the major character sum. -/
  a : Signal
  /-- Amplitude at the positive unit frequency of the minor pair. -/
  b : ℂ
  /-- Amplitude at the negative unit frequency of the minor pair. -/
  c : ℂ
  live : b ≠ 0 ∨ c ≠ 0

variable {q : C22ProjectiveRoot} {g : F} {R P N : Keys}

/-- Major wave sum determined by the line coefficients. -/
abbrev Line.high (L : Line q g R) := spread q g R L.a
/-- Minor pair of opposite waves determined by the line coefficients. -/
abbrev Line.low (L : Line q g R) := pair q g L.b L.c

/-- Vanishing of sum and difference on the corresponding affine frequency sets. -/
structure Tracks (L : Line q g R) (z l : F) (P N : Keys) : Prop where
  plus : ∀ t, z+t*l ∈ P → L.high t + L.low t = 0
  minus : ∀ t, z+t*l ∈ N → L.high t - L.low t = 0

theorem minority_live {A B : Signal} {y d : F} (z : F)
    (v : ChannelsAt q (liftRows y d R) (liftRows y d ends) P N A B)
    (h : max (liftRows y d R).card (liftRows y d ends).card ≤ (P ∪ N).card) :
    pull q y d z B 1 ≠ 0 ∨ pull q y d z B (-1) ≠ 0 := by
  by_contra hg
  have h₁ : pull q y d z B 1 = 0 := Classical.byContradiction fun e => hg (Or.inl e)
  have h₂ : pull q y d z B (-1) = 0 := Classical.byContradiction fun e => hg (Or.inr e)
  have hb : B = 0 := by
    funext u
    by_contra he
    have hu := v.right u he
    rcases Finset.mem_image.mp hu with ⟨x,hx,rfl⟩
    have hw : pull q y d z B x ≠ 0 := mul_ne_zero he (capWave_ne _ _)
    rw [ends,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hw h₁
    exact hw h₂
  exact v.nontrivial (zero_if_one_slice v.left v.right v.plus v.minus h (Or.inr hb))

theorem read_line {A B : Signal} {y d : F} (z l : F) (hd : d ≠ 0)
    (v : ChannelsAt q (liftRows y d R) (liftRows y d ends) P N A B)
    (h : max (liftRows y d R).card (liftRows y d ends).card ≤ (P ∪ N).card) :
    ∃ L : Line q (d*l) R, Tracks L z l P N := by
  let L : Line q (d*l) R :=
    ⟨pull q y d z A,pull q y d z B 1,pull q y d z B (-1),minority_live z v h⟩
  refine ⟨L,?_,?_⟩
  · intro t ht
    have hp := v.plus _ ht
    rw [ft_add,Pi.add_apply,expand_ft z l t hd v.left,
      expand_ft z l t hd v.right,spread_ends,← mul_add] at hp
    exact (mul_eq_zero.mp hp).resolve_left (capWave_ne _ _)
  intro t ht
  have hn := v.minus _ ht
  rw [ft_sub,Pi.sub_apply,expand_ft z l t hd v.left,
    expand_ft z l t hd v.right,spread_ends,← mul_sub] at hn
  exact (mul_eq_zero.mp hn).resolve_left (capWave_ne _ _)

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
