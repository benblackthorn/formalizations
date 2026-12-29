module

public import Cyc22DigitsLabelCentralFlatJetCovariance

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

/-- Cyclic shift of the three coordinates by one place. -/
abbrev turn3 (x : Labels) : Labels := ![x 1,x 2,x 0]
/-- Exchange of the final two entries of a triple. -/
abbrev reverse3 (x : Labels) : Labels := ![x 0,x 2,x 1]

/-- The sign is uniform in the intermediate keys. -/
abbrev Renamed (x y : Labels) : Prop :=
  ∃ s : ℤ, ∀ (g : CoeffRow) (a b c : F),
    pairWith g (orbit x a b c) = s * pairWith g (orbit y a b c)

variable {x y z : Labels}

theorem Renamed.trans (h : Renamed x y) (k : Renamed y z) : Renamed x z := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨t,ht⟩ := k
  exact ⟨p*t,fun g a b c => by rw [hp,ht,mul_assoc]⟩

theorem turn_renamed (x : Labels) : Renamed (turn3 x) x := by
  refine ⟨1,fun g a b c => ?_⟩
  have he (u v w : F) : dotAt (turn3 x) u v w = dotAt x w u v := by
    simp [turn3,dotAt]
    ring
  simp only [orbit_at,he]
  ring

theorem reverse_renamed (x : Labels) : Renamed (reverse3 x) x := by
  refine ⟨-1,fun g a b c => ?_⟩
  have he (u v w : F) : dotAt (reverse3 x) u v w = dotAt x u w v := by
    simp [reverse3,dotAt]
    ring
  simp only [orbit_at,he]
  ring

theorem turn_sites (x : Labels) : Sites (turn3 x) = Sites x := by
  ext a
  simp [Sites,turn3,or_comm,or_left_comm]

theorem same_head (hx : Clean x) (he : Sites x = Sites y)
    (h₀ : x 0 = y 0) : Renamed x y := by
  have hh (i : Fin 3) (hi : x i ≠ x 0) : x i = y 1 ∨ x i = y 2 := by
    have hi' : x i ∈ Sites y := he ▸ in_sites x i
    rw [Sites,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hi'
    exact hi'.resolve_left (fun e => hi (e.trans h₀.symm))
  rcases hh 1 hx.1.symm with h₁|h₁
  · have h₂ := (hh 2 hx.2.1.symm).resolve_left (fun e => hx.2.2 (h₁.trans e.symm))
    have he' : x = y := by funext i; fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂
    subst x
    exact ⟨1,fun _ _ _ _ => (one_mul _).symm⟩
  have h₂ := (hh 2 hx.2.1.symm).resolve_right (fun e => hx.2.2 (h₁.trans e.symm))
  have he' : x = reverse3 y := by
    funext i
    fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂
  rw [he']
  exact reverse_renamed y

theorem rename_sites (hx : Clean x) (he : Sites x = Sites y) :
    Renamed x y := by
  have h₀ : x 0 ∈ Sites y := he ▸ in_sites x 0
  rw [Sites,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at h₀
  rcases h₀ with h|h|h
  · exact same_head hx he h
  · exact (same_head hx (he.trans (turn_sites y).symm) h).trans
      (turn_renamed y)
  exact (same_head hx
    ((he.trans (turn_sites y).symm).trans (turn_sites (turn3 y)).symm) h).trans
      ((turn_renamed (turn3 y)).trans (turn_renamed y))

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
