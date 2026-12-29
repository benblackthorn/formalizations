module

public import Cyc22DigitsLabelCentralFlatJetSecant

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {y t : Labels} {T : Keys} {r s x : F}

theorem read_line (hn : ray y r s ≠ 0) (hp : incident y r s x) :
    ∃ a : ℂ, ∀ i, point y x i = point y r i + a * ray y r s i := by
  obtain ⟨a,ha⟩ := (axle_parallel hn).mp hp
  refine ⟨a,fun i => ?_⟩
  rw [← ha i,ray,Pi.sub_apply]
  ring

theorem line_meets (hn : ray y r s ≠ 0) (hp : ∀ x ∈ T, incident y r s x)
    (he : br (ray y r s) (point y r) ones = 0) : Coupled y T := by
  intro u hu v hv
  obtain ⟨a,ha⟩ := read_line hn (hp u hu)
  obtain ⟨b,hb⟩ := read_line hn (hp v hv)
  calc
    _ = (a-b) * br (ray y r s) (point y r) ones := by
      simp only [br,ha,hb]
      ring
    _ = 0 := by rw [he,mul_zero]

theorem secant_iff : Secant y T ↔ RowLine y T ∧ ¬Coupled y T := by
  refine ⟨fun h => ⟨secant_line h,secant_off h⟩,?_⟩
  rintro ⟨⟨a,ha,b,hb,hn,hp⟩,hc⟩
  exact ⟨a,ha,b,hb,fun e => hc (line_meets hn hp e),hp⟩

/-- Reversing the role of the present and omitted triples
negates and transposes the character array. No disjointness. -/
theorem line_swap (h : RowLine y (Sites t)) : Coupled t (Sites y) := by
  obtain ⟨a,_,b,_,hn,hp⟩ := h
  have he (i : Fin 3) : ∃ c : ℂ, ∀ j,
      point t (y j) i = -(point y a j + c * ray y a b j) := by
    obtain ⟨c,hc⟩ := read_line hn (hp _ (in_sites t i))
    refine ⟨c,fun j => ?_⟩
    rw [← hc j]
    exact C22Digits.Center.tone_swap (t i) (y j)
  obtain ⟨a₀,h₀⟩ := he 0
  obtain ⟨a₁,h₁⟩ := he 1
  obtain ⟨a₂,h₂⟩ := he 2
  intro u hu v hv
  obtain ⟨i,rfl⟩ := site_slot hu
  obtain ⟨j,rfl⟩ := site_slot hv
  simp only [br,ones,h₀,h₁,h₂]
  ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
