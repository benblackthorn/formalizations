module

public import Cyc22PaleyBandEightHighApart
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open BandSeven.Parity

/-- Choose the hole ray first. In a mirror frame all four different
minority rays are allowed, including the doubled ray. -/
abbrev Cross := Σ i : Fin 5, ↥((Finset.univ : Finset (Fin 5)).erase i)
/-- Alternatives of a flat frame with cross data or an oblique frame with gap. -/
abbrev Form := ((Bool × Fin 5) × Cross) ⊕ (Fin 10 × Fin 5)
/-- Two origins and two parity choices paired with a frame form. -/
abbrev Parameters := (F × F) × (Bool × Bool) × Form

/-- Frame lookup index specified by a form. -/
@[expose] def key : Form → Index
  | .inl ((b,n),_) => flat b n
  | .inr (n,_) => oblique n

/-- Index of the gap radius specified by a form. -/
@[expose] def gap : Form → Fin 5
  | .inl (_,s) => s.1
  | .inr (_,j) => j

/-- Short-pair representative read from the form. -/
@[expose] def small : Form → F
  | .inl (_,s) => fourRay s.2.val
  | .inr (_,j) => 2*fourRay j

theorem small_ne (a : Form) : small a ≠ 0 := by
  rcases a with ⟨_,s⟩|⟨_,j⟩
  · exact four_ray_ne s.2.val
  · exact mul_ne_zero (by decide) (four_ray_ne j)

theorem cross_card : Fintype.card Cross = 5*4 := by
  unfold Cross
  rw [Fintype.card_sigma]
  simp

theorem parameter_card : Fintype.card Parameters = 121000 := by
  simp only [Parameters,Form,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_bool,ZMod.card,cross_card]

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
