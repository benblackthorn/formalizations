module

public import Cyc22RestRay
public import Cyc22PaleyEightNoSpareFourFlat

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic renaming H → cut3

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FourCut

open FiveCut

/-- Coefficient indexed by 6 in the four-cut polynomial product. -/
abbrev s₆ (b : F) := 2*b-1
/-- Coefficient indexed by 5 in the four-cut polynomial product. -/
abbrev s₅ (c : F) := -2*c
/-- Coefficient indexed by 4 in the four-cut polynomial product. -/
abbrev s₄ (b d : F) := b^2-2*b+2*d
/-- Coefficient indexed by 3 in the four-cut polynomial product. -/
abbrev s₃ (b c : F) := 2*c-2*b*c
/-- Coefficient indexed by 2 in the four-cut polynomial product. -/
abbrev s₂ (b c d : F) := c^2-b^2+2*b*d
/-- Coefficient indexed by 1 in the four-cut polynomial product. -/
abbrev s₁ (b c d : F) := 2*b*c-2*d*c
/-- Coefficient indexed by 0 in the four-cut polynomial product. -/
abbrev s₀ :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.holes

/-- Seven coefficient identities from degree nine down to degree three. -/
structure Terms (b c d e f : F) : Prop where
  ninth : s₆ b + e = 0
  eighth : s₅ c + f = 0
  seventh : s₄ b d + e*s₆ b = 0
  sixth : s₃ b c + e*s₅ c + f*s₆ b = 0
  fifth : s₂ b c d + e*s₄ b d + f*s₅ c = 0
  fourth : s₁ b c d + e*s₃ b c + f*s₄ b d = 0
  third : s₀ c d + e*s₂ b c d + f*s₃ b c = 0

theorem slope_terms {b c d e f : F} (h : ∀ t, cut3 e f t *
    (cut4 1 b (-b-c) (d+c) t * cut4 (-1) b (b-c) (d-c) t) = 0) :
    Terms b c d e f := by
  have z := compare9 (s₆ b + e) (s₅ c + f)
    (s₄ b d + e*s₆ b) (s₃ b c + e*s₅ c + f*s₆ b)
    (s₂ b c d + e*s₄ b d + f*s₅ c)
    (s₁ b c d + e*s₃ b c + f*s₄ b d)
    (s₀ c d + e*s₂ b c d + f*s₃ b c)
    (e*s₁ b c d + f*s₂ b c d) (e*s₀ c d + f*s₁ b c d) (f*s₀ c d)
    (by
      intro x
      have k := h x
      unfold cut3 cut4 at k
      simp only [s₆,s₅,s₄,s₃,s₂,s₁,s₀,AdjFold.TwoDouble.holes]
      linear_combination k)
  obtain ⟨r,s,t,u,v,w,x⟩ := z
  exact ⟨r,s,t,u,v,w,x⟩

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
