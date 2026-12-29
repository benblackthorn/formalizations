module

public import Cyc22PaleyBandSixUpperTriple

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

variable {P : Keys} {u w : F}

theorem symmetric (h : Three P u 0) :
    ∃ i, u = -(fourRay i)^2 ∧ P = fourTriple 0 i := by
  obtain ⟨a,b,c,hab,_,_,e⟩ := Finset.card_eq_three.mp h.size
  obtain ⟨s,hs,hn⟩ : ∃ s ∈ P, s ≠ 0 := by
    by_cases ha : a = 0
    · exact ⟨b,by rw [e]; simp,fun he => hab (ha.trans he.symm)⟩
    · exact ⟨a,by rw [e]; simp,ha⟩
  have e₁ : u = -s^2 := by
    apply mul_right_cancel₀ hn
    have g := h.root s hs
    calc
      _ = (s^3+u*s-0)+(-s^2)*s := by ring
      _ = _ := by rw [g,zero_add]
  obtain ⟨i,hi⟩ := four_ray_cover s hn
  have e₂ : u = -(fourRay i)^2 := by
    rcases hi with hi|hi <;> rewrite [e₁,hi] <;> ring
  refine ⟨i,e₂,roots_unique h ⟨four_triple_size 0 i,?_⟩⟩
  intro x hx
  simp only [fourTriple,fourWings,Finset.mem_insert,Finset.mem_singleton] at hx
  rw [e₂]
  rcases hx with rfl|rfl|rfl <;> ring

theorem scale (h : Three P u w) (hw : w ≠ 0) :
    ∃ l : F, l ≠ 0 ∧ u = 4*l^2 ∧ w = 5*l^3 := by
  have e := (product_relation h).resolve_left hw
  have hu : u ≠ 0 := by
    intro he
    rw [he] at e
    exact pow_ne_zero 2 hw (by simpa using e)
  let l := 3*w/u
  have el : l*u = 3*w := div_mul_cancel₀ _ hu
  have h₁ : u = 4*l^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hu)
    calc
      _ = (4*9*4:F)*u^3 := by rw [show (4*9*4:F)=1 by decide]; ring
      _ = 4*9*w^2 := by rw [e]; ring
      _ = 4*(l*u)^2 := by rw [el]; ring
      _ = _ := by ring
  have h₂ : w = 5*l^3 := by
    apply mul_left_cancel₀ (by decide : (3:F) ≠ 0)
    calc
      _ = l*(4*l^2) := el.symm.trans (congrArg (l * ·) h₁)
      _ = 3*5*l^3 := by rw [show (3:F)*5=4 by decide]; ring
      _ = _ := by ring
  exact ⟨l,fun he => hu (by rw [h₁,he]; ring),h₁,h₂⟩

end Reduce

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
