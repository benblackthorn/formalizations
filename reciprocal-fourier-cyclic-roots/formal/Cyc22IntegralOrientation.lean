module

public import Cyc22IntegralAlign

/-! Orient the slope by a single admissible column parity flip, leaving all row labels intact. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
  renaming even_zero → parity_zero

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open AdjFold.EvenCenter AdjFold.EvenCenter.Upper

variable {p : Masks} {Q : Quad} {t r d c : F} {f g : Digits}

/-- Negation of the parameter only when it equals three. -/
@[expose] def orient (c : F) : F := if c = 3 then -c else c

/-- Parity translation selected by comparison with three. -/
@[expose] def parityTurn (c : F) : Spins := (0, (0, if c = 3 then 1 else 0))

theorem orient_square (c : F) : orient c ^ 2 = c ^ 2 := by
  unfold orient
  split <;> simp

theorem orient_sign (c : F) : orient c ≠ 3 := by
  unfold orient
  split
  · rename_i h
    rw [h]
    decide
  · assumption

theorem even_after (W : Shore) (c : F) :
    cuts (turn (parityTurn c).2 W) 0 = if c = 3 then cuts W 1 else cuts W 0 := by
  by_cases h : c = 3
  · have e := cuts_slope_zero W 1 1
    rw [show (1 : ZMod 2) + 1 = 0 by decide] at e
    simp only [parityTurn, ite_eq_left h]
    exact e
  · simp only [parityTurn, ite_eq_right h]
    change cuts (turn 0 W) _ = _
    rw [turn_zero]

theorem odd_after (W : Shore) (c : F) :
    cuts (turn (parityTurn c).2 W) 1 = if c = 3 then cuts W 0 else cuts W 1 := by
  by_cases h : c = 3
  · have e := cuts_slope_zero W 0 1
    rw [zero_add] at e
    simp only [parityTurn, ite_eq_left h]
    exact e
  · simp only [parityTurn, ite_eq_right h]
    change cuts (turn 0 W) _ = _
    rw [turn_zero]

theorem Aligned.plus_key (h : Aligned p Q t d f g) (l : Leading Q t r c f g)
    {x : F} (e : (x - d) * (quartic t (x - d) + c * (x - d - r)) = 0) :
    x ∈ cuts p.2 0 := by
  rw [h.tracks.left]
  rcases mul_eq_zero.mp e with h0 | h0
  · exact Or.inl (sub_eq_zero.mp h0)
  obtain ⟨i, hi⟩ := l.plus _ h0
  exact Or.inr ⟨i, by rw [hi, sub_add_cancel]⟩

theorem Aligned.minus_key (h : Aligned p Q t d f g) (l : Leading Q t r c f g)
    {x : F} (e : (x - d) * (quartic t (x - d) - c * (x - d - r)) = 0) :
    x ∈ cuts p.2 1 := by
  rw [h.tracks.right]
  rcases mul_eq_zero.mp e with h0 | h0
  · exact Or.inl (sub_eq_zero.mp h0)
  obtain ⟨i, hi⟩ := l.minus _ h0
  exact Or.inr ⟨i, by rw [hi, sub_add_cancel]⟩

theorem Aligned.column (h : Aligned p Q t d f g) (l : Leading Q t r c f g)
    (j : Jet) (ht : j.t = t) (hr : j.r = r) (hd : j.d = d) (hc : j.c = orient c)
    (i : Fin 22) (hi : colValue j i = 0) : i ∈ (act (parityTurn c) p).2 := by
  change i ∈ turn (parityTurn c).2 p.2
  dsimp only [colValue] at hi
  rw [ht, hr, hd, hc, orient] at hi
  by_cases hb : i.val % 2 = 0
  · apply cuts_at _ _ ((parity_zero i).mpr hb)
    rw [even_after]
    rw [ite_eq_left hb] at hi
    by_cases he : c = 3
    · rw [ite_eq_left he]
      rw [ite_eq_left he, neg_mul, ← sub_eq_add_neg] at hi
      exact h.minus_key l hi
    · rw [ite_eq_right he]
      rw [ite_eq_right he] at hi
      exact h.plus_key l hi
  · apply cuts_at _ _ (parity_one hb)
    rw [odd_after]
    rw [ite_eq_right hb] at hi
    by_cases he : c = 3
    · rw [ite_eq_left he]
      rw [ite_eq_left he, neg_mul, sub_neg_eq_add] at hi
      exact h.plus_key l hi
    · rw [ite_eq_right he]
      rw [ite_eq_right he] at hi
      exact h.minus_key l hi

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
