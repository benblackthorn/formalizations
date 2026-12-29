module

public import Cyc22PaleyBandSixUpperTie
public import Cyc22PaleyBandSixUpperPolys
import Mathlib.Data.Finset.Card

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

namespace Tied

/-- Three-element set satisfying the specified monic cubic. -/
structure Triple (P : Keys) (s A B : F) : Prop where
  size : P.card = 3
  root : ∀ x ∈ P, x^3-s*x^2+A*x-B = 0

/-- Two triples with opposite sums and separate lower cubic coefficients. -/
structure SignedPair (P N : Keys) (s A B C D : F) : Prop where
  plus : Triple P s A B
  minus : Triple N (-s) C D
  apart : Disjoint P N
  normal : s = 0 ∨ s = 3

variable {P N : Keys} {s A B C D : F}

theorem card_six (h : SignedPair P N s A B C D) : (P ∪ N).card = 6 := by
  rw [Finset.card_union_of_disjoint h.apart,h.plus.size,h.minus.size]

theorem triple_of (hp : P.card = 3) (he : ∑ x ∈ P, x = s) :
    ∃ A B, Triple P s A B := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hp
  have h : x ∉ ({y,z} : Keys) := by simp [hxy,hxz]
  rw [Finset.sum_insert h,Finset.sum_insert
    (show y ∉ ({z} : Keys) by simp [hyz]),Finset.sum_singleton] at he
  refine ⟨x*y+x*z+y*z,x*y*z,hp,?_⟩
  intro t ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rw [← he]
  rcases ht with rfl|rfl|rfl <;> ring

theorem choose_scale (v : F) : ∃ l : F, l ≠ 0 ∧ (v*l = 0 ∨ v*l = 3) := by
  by_cases h : v = 0
  · exact ⟨1,one_ne_zero,.inl (by rw [h,zero_mul])⟩
  exact ⟨3/v,div_ne_zero (by decide) h,.inr (by rw [mul_comm,div_mul_cancel₀ _ h])⟩

/-- The same choice is made on the original two masks, while the
scale is inverted only on restoring the physical column layers. -/
theorem actual {q : C22ProjectiveRoot} {U V : Shore} (h : (U,V) ∈ live q)
    (hu : majority U = 5) (hv : majority V = 3) :
    ∃ (z k l : F) (t : Bool) (M P N : Keys) (s A B C D : F),
      l ≠ 0 ∧ U = facing (arcs z l M) {z} t ∧ V = pack (arcs k l⁻¹ P) (arcs k l⁻¹ N) ∧
      M.card = 5 ∧ SignedPair P N s A B C D ∧ ReadyFive M P N := by
  obtain ⟨z,k,t,move⟩ := chamber_five_three h hu hv
  obtain ⟨l,hl,hnorm⟩ := choose_scale ((∑ x ∈ keys V 0, x)-3*k)
  obtain ⟨M,P,N,hU,hV,hm,hp,hn,hd,hs,h₅,_⟩ := move l hl
  have h₀ : (keys V 0).card = 3 := by
    rw [hV,pack_even,arc_card k (inv_ne_zero hl),hp]
  have h₁ : tone k l (keys V 0) = P := by
    rw [hV,pack_even]
    have ht := peel_unique k (inv_ne_zero hl) P
    rw [peel,inv_inv] at ht
    exact ht
  rw [← tone_sum k hl h₀,h₁] at hnorm
  have h₂ : (∑ x ∈ N, x) = -(∑ x ∈ P, x) := by rw [← zero_sub,← hs]; ring
  obtain ⟨A,B,p⟩ := triple_of hp rfl
  obtain ⟨C,D,n⟩ := triple_of hn h₂
  exact ⟨z,k,l,t,M,P,N,_,A,B,C,D,hl,hU,hV,hm,⟨p,n,hd,hnorm⟩,ready_five hm h₅⟩

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
