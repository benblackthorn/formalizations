module

import Cyc22SevenGauss
public import Cyc22TwelveEightTone

/-! Recover both actual column keys and the single class carrying all three omitted row keys. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
  renaming fifth_sign → fifth_values

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore} {X : Keys} {t h : F} {ε : Bool}

theorem Frame.real_columns (fr : Frame U V X t h) (r : Tone V h ε) :
    V = Plane.columns h ε := by
  have mn := (Plane.sign_ne (Plane.mark_sign ε)).1
  have even : keys V 0 = Plane.paint h (-Plane.mark ε) := by
    ext x
    rw [Plane.color]
    by_cases eq : x = h
    · subst x
      rw [sub_self, zero_pow (by decide : 5 ≠ 0)]
      exact iff_of_false (fun hx => fr.not_hole (Or.inl hx) rfl)
        (Ne.symm (neg_ne_zero.mpr mn))
    · have nx := sub_ne_zero.mpr eq
      rw [← (r (x - h) nx).1, positive_iff V h nx, sub_add_cancel]
  have odd : keys V 1 = Plane.paint h (Plane.mark ε) := by
    ext x
    rw [Plane.color]
    by_cases eq : x = h
    · subst x
      rw [sub_self, zero_pow (by decide : 5 ≠ 0)]
      exact iff_of_false (fun hx => fr.not_hole (Or.inr hx) rfl) (Ne.symm mn)
    · have nx := sub_ne_zero.mpr eq
      rw [← (r (x - h) nx).2, fr.negative_iff nx, sub_add_cancel]
  exact (pack_keys V).symm.trans (by rw [even, odd, Plane.columns])

theorem Frame.real_holes (fr : Frame U V X t h) (same : Same q V X t h) (r : Tone V h ε) :
    ∃ δ, Xᶜ ⊆ Plane.paint t (Plane.mark δ) := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (Xᶜ).card by rw [fr.holes]; decide)
  have ax := fr.offset_ne same hx
  obtain ⟨δ, hδ⟩ := mark_for (fifth_values _ ax)
  refine ⟨δ, ?_⟩
  intro y hy
  have ay := fr.offset_ne same hy
  have match' : shade V h (y - t) = shade V h (x - t) :=
    lifted_match (same x hx y hy) ax ay (mul_comm _ _)
  exact Plane.color.mpr ((Tone.agree r ay ax match').trans hδ)

theorem recover (m : (U, V) ∈ branch q 8 0) :
    ∃ (t h : F) (δ ε : Bool) (X : Keys), Plane.Oriented U X {t} ∧
    (Xᶜ).card = 3 ∧ Xᶜ ⊆ Plane.paint t (Plane.mark δ) ∧ V = Plane.columns h ε := by
  obtain ⟨X, t, h, fr, same⟩ := actual_three m
  obtain ⟨ε, r⟩ := fr.tone same
  obtain ⟨δ, p⟩ := fr.real_holes same r
  exact ⟨t, h, δ, ε, X, fr.rows, fr.holes, p, fr.real_columns r⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
