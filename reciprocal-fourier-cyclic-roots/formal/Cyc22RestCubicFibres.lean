module

public import Cyc22RestCubicScale

/-! Read the opposite oriented triples with the same scale. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed

attribute [local instance] primeFact

/-- Cubic map given by the cube plus four times the argument. -/
@[expose] def hill (t : F) : F := t^3+4*t

theorem hill_root {t : F} : hill t = 5 ↔ t ∈ pole := by
  have he : hill t - 5 = (t-1)*(t-2)*(t+3) := by
    calc
      _ = t^3+(-7)*t+6 := by
        rw [show (-7:F) = 4 by decide, show (6:F) = -5 by decide]
        unfold hill
        ring
      _ = _ := by ring
  rw [← sub_eq_zero, he]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, pole,
    Finset.mem_insert, Finset.mem_singleton]
  exact or_assoc

theorem hill_minus (t : F) : hill (-t) = -hill t := by unfold hill; ring

theorem single_fibre {P : Keys} {k l : F} (hp : P.card = 3) (hl : l ≠ 0)
    (hh : ∀ x ∈ P, (x-k)^3 + 4*l^2*(x-k) = 5*l^3) :
    P = copy k l pole := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    let t := (x-k)/l
    have he : l*t = x-k := by rw [mul_comm]; exact div_mul_cancel₀ _ hl
    have ht : hill t = 5 := by
      apply mul_right_cancel₀ (pow_ne_zero 3 hl)
      calc
        _ = (l*t)^3 + 4*l^2*(l*t) := by unfold hill; ring
        _ = _ := by rw [he, hh x hx]
    exact Finset.mem_image.mpr ⟨t, hill_root.mp ht, by rw [he]; ring⟩
  · rw [copy_card _ _ hl, hp]
    exact le_of_eq (by decide : pole.card = 3)

theorem two_fibres {P N : Keys} {k B C D : F} (hp : P.card = 3) (hn : N.card = 3)
    (hd : C ≠ D) (h : ∀ x ∈ P, (x-k)^3+B*(x-k) = C)
    (g : ∀ x ∈ N, (x-k)^3+B*(x-k) = D) :
    ∃ l : F, l ≠ 0 ∧ P = copy k l pole ∧ N = copy k (-l) pole := by
  obtain ⟨hc, he⟩ := cubic_trace hp h
  obtain ⟨hD, hb, hnz, hs⟩ := distinct_pair hd hc he (cubic_trace hn g).2
  obtain ⟨l, hl, hB, hC⟩ := recover_scale hb hnz hs
  refine ⟨l, hl, single_fibre hp hl ?_, single_fibre hn (neg_ne_zero.mpr hl) ?_⟩
  · intro x hx
    rw [← hB, h x hx, hC]
  · intro x hx
    calc
      _ = (x-k)^3+B*(x-k) := by rw [hB]; ring
      _ = _ := by rw [g x hx, hD, hC]; ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
