module

import Cyc22BandEightConstantRowsShore
public import Cyc22PaleyBandEightFifthQuartic
import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  renaming different → apart_neg

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

open BandSeven.Parity

/-- Four signed residues at a given scale and its triple. -/
@[expose] def paired (x : F) : Keys := {x,-x,3*x,-(3*x)}

theorem paired_mem {x t : F} :
    t ∈ paired x ↔ t = x ∨ t = -x ∨ t = 3*x ∨ t = -(3*x) := by
  simp [paired]

theorem paired_card {x : F} (hx : x ≠ 0) : (paired x).card = 4 := by
  have h₁ : x ≠ 3*x := by
    intro he
    apply mul_ne_zero (show (2:F) ≠ 0 by decide) hx
    linear_combination -he
  have h₂ : x ≠ -(3*x) := by
    intro he
    apply mul_ne_zero (show (4:F) ≠ 0 by decide) hx
    linear_combination he
  have h₃ : -x ≠ 3*x := by
    intro he
    exact h₂ (by linear_combination -he)
  have h₄ := apart_neg (mul_ne_zero (show (3:F) ≠ 0 by decide) hx)
  have ha : x ∉ ({-x,3*x,-(3*x)} : Keys) := by simp [apart_neg hx,h₁,h₂]
  have hb : -x ∉ ({3*x,-(3*x)} : Keys) := by simp [h₃,h₁]
  have hc : 3*x ∉ ({-(3*x)} : Keys) := by simp [h₄]
  rw [paired,Finset.card_insert_of_notMem ha,Finset.card_insert_of_notMem hb,
    Finset.card_insert_of_notMem hc,Finset.card_singleton]

theorem paired_criterion {t x : F} : t ∈ paired x ↔ t^2=x^2 ∨ t^2=9*x^2 := by
  rw [paired_mem]
  have f (a : F) : t^2=a^2 ↔ t=a ∨ t= -a := by
    rw [← sub_eq_zero,show t^2-a^2=(t-a)*(t- -a) by ring,mul_eq_zero,
      sub_eq_zero,sub_eq_zero]
  rw [show 9*x^2=(3*x)^2 by ring,f,f,or_assoc]

variable {p : Panel}

theorem ratio_nine (hz : 0 ∉ p.points) (hs : p.total = 0)
    (hc : qc p = 9*(qa p)^2) :
    ∃ x : F, x ≠ 0 ∧ p.points = paired x := by
  have he : qb p = 0 := by
    have he := (quartic_pieces hz hs).1
    rw [hc] at he
    apply mul_right_cancel₀
      (mul_ne_zero (show (15:F) ≠ 0 by decide) (pow_ne_zero 2 (qlive hz hs).2))
    linear_combination he
  have ht (t : F) (h : t ∈ p.points) : t^2=qa p ∨ t^2=9*qa p := by
    have hr := quartic p h
    rw [hs,he,hc] at hr
    have hf : (t^2-qa p)*(t^2-9*qa p) = 0 := by
      have char11 : (11 : F) = 0 := by decide
      linear_combination hr - qa p*t^2*char11
    exact (mul_eq_zero.mp hf).imp sub_eq_zero.mp sub_eq_zero.mp
  have hr : ∃ x : F, x^2 = qa p := by
    rcases ht p.a ((p.mem _).mpr (.inl rfl)) with h|h
    · exact ⟨p.a,h⟩
    · refine ⟨4*p.a,?_⟩
      have char11 : (11 : F) = 0 := by decide
      linear_combination 16*h + 13*qa p*char11
  obtain ⟨x,hx⟩ := hr
  have hn : x ≠ 0 := fun h => (qlive hz hs).2 (by rw [← hx,h]; ring)
  refine ⟨x,hn,Finset.eq_of_subset_of_card_le ?_ (by rw [p.card,paired_card hn])⟩
  intro t h
  rw [paired_criterion,hx]
  exact ht t h

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
