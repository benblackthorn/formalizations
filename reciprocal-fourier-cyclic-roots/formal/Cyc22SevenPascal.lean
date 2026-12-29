module

public import Cyc22SevenLowMoments
public import Cyc22SevenColourSpan

/-!
# Derive the two Pascal restrictions directly from the physical complex dependence
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Reject all three bad choices for the last argument: the two old points,
and minus their sum. Four distinct points suffice even when these exceptions overlap. -/
theorem select_three (T : Finset F) (hT : T.card = 4) :
    ∃ u ∈ T, ∃ v ∈ T, ∃ w ∈ T, vand u v w ≠ 0 ∧ u+v+w ≠ 0 := by
  obtain ⟨u, hu, v, hv, z, _, hq⟩ := quartic_witness T hT
  have hn : v ≠ u := by
    intro he
    apply hq
    rw [he]
    simp [quarticMinor]
  by_contra h
  have hs : T ⊆ ({u, v, -(u+v)} : Finset F) := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    by_cases h₁ : w = u
    · exact .inl h₁
    by_cases h₂ : w = v
    · exact .inr (.inl h₂)
    have he : u+v+w = 0 := by
      by_contra hh
      exact h ⟨u, hu, v, hv, w, hw,
        mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hn) (sub_ne_zero.mpr h₁))
          (sub_ne_zero.mpr h₂), hh⟩
    exact .inr (.inr (add_left_cancel (he.trans (add_neg_cancel (u+v)).symm)))
  have hcard := Finset.card_le_card hs
  have h₁ := Finset.card_insert_le u ({v, -(u+v)} : Finset F)
  have h₂ := Finset.card_insert_le v ({-(u+v)} : Finset F)
  rw [Finset.card_singleton] at h₂
  omega

/-- The two field equalities apply to every extracted chart, not only to a proposed
list of survivors. No polynomial-degree or Pascal-minor hypothesis is supplied. -/
theorem minority_equations {q : C22ProjectiveRoot} {U V : Shore}
    (R : Rows q U V) (C : Columns V) :
    (∑ r ∈ C.E, (r^2-1)) = 0 ∧ (∑ r ∈ C.E, (r^3-r)) = 0 := by
  let y := c22ActualSiteResidue R.j
  let L := fun x : F => C.d*(y-x)
  let T := (Finset.univ \ R.M).image L
  have hi : Function.Injective L := by
    intro i j he
    have e : y-i = y-j := mul_left_cancel₀ C.hd he
    calc
      _ = y-(y-i) := by ring
      _ = y-(y-j) := by rw [e]
      _ = _ := by ring
  have ht : T.card = 4 := by
    unfold T
    rw [Finset.card_image_of_injective _ hi, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, ZMod.card, R.card]
  obtain ⟨a, b, hp⟩ := colour_span R C
  have hs (u : F) (hu : u ∈ T) :
      transform (capWave q) C.E u = a * capWave q u + b * capWave q (-u) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact hp x (Finset.mem_sdiff.mp hx).2
  obtain ⟨u, hu, v, hv, w, hw, hne, hsum⟩ := select_three T ht
  exact detect C.E u v w hne hsum
    (colour_zero q C.E a b u v w (hs u hu) (hs v hv) (hs w hw))

/-- A residual would therefore supply an unlisted size-three or size-four solution. -/
theorem residual_requires_other {q : C22ProjectiveRoot} {U V : Shore}
    (hc : (U,V) ∈ positiveSites q 8 9) (hu : majority U = 7)
    (hn : (U,V) ∉ EightField.deleted) :
    ∃ E : Finset F, E ⊆ live ∧ (E.card = 3 ∨ E.card = 4) ∧
      (∑ r ∈ E, (r^2-1)) = 0 ∧ (∑ r ∈ E, (r^3-r)) = 0 ∧
      E ≠ plus ∧ E ≠ minus ∧ E ≠ symmetricColour := by
  obtain ⟨R, C, _, hp, hm, hs⟩ := residual_colours hc hu hn
  obtain ⟨h₂, h₃⟩ := minority_equations R C
  exact ⟨C.E, C.liveE, C.size, h₂, h₃, hp, hm, hs⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
