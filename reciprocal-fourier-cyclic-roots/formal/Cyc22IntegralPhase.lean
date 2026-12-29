module

public import Cyc22IntegralReverse

/-! The forced quartic, obstruction to displacement and nonvanishing linear slope. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

variable {t a b p h c : F}

theorem ReverseData.entries (m : ReverseData t a b p h c) :
    h = t ∧ p = t ^ 2 + 6 ∧ b = t ^ 3 + 7 * t ∧ a = t ^ 4 + 3 * t ^ 2 - 1 := by
  have two : (2 : F) ≠ 0 := by decide
  have z : (11 : F) = 0 := by decide
  have hh : h = t := by
    apply mul_left_cancel₀ two
    linear_combination m.first
  have hp : p = t ^ 2 + 6 := by
    have e := m.second
    rw [hh] at e
    apply mul_left_cancel₀ two
    linear_combination e - z
  have hb : b = t ^ 3 + 7 * t := by
    have e := m.third
    rw [hh, hp] at e
    apply mul_left_cancel₀ two
    linear_combination e
  have ha : a = t ^ 4 + 3 * t ^ 2 - 1 := by
    have e := m.fourth
    rw [hh, hp, hb] at e
    apply mul_left_cancel₀ two
    linear_combination e + (t ^ 2 - 2) * z
  exact ⟨hh, hp, hb, ha⟩

theorem ReverseData.obstruction (m : ReverseData t a b p h c) :
    t * ((t ^ 2 + 2) * (t ^ 2 + 3)) = 0 := by
  obtain ⟨hh, hp, hb, ha⟩ := m.entries
  have e := m.fifth
  rw [hh, hp, hb, ha] at e
  apply mul_left_cancel₀ (show (-2 : F) ≠ 0 by decide)
  linear_combination e

/-- Phase correction involving the leading even polynomial expressions. -/
@[expose] def phaseSquare (t : F) : F :=
  2 * (t ^ 2 + 6) * (t ^ 4 + 3 * t ^ 2 - 1) + (t ^ 3 + 7 * t) ^ 2 -
    (7 * t ^ 6 + 35 * t ^ 4 + 21 * t ^ 2 + 1)

theorem ReverseData.phase (m : ReverseData t a b p h c) : c ^ 2 = phaseSquare t := by
  obtain ⟨hh, hp, hb, ha⟩ := m.entries
  have e : h ^ 2 + 2 * p = 3 * t ^ 2 + 1 := by
    have he := m.second
    rw [hh] at he ⊢
    linear_combination he
  have g : 2 * b + 2 * h * p = 4 * t ^ 3 + 4 * t := by
    have he := m.third
    rw [e, hh] at he
    rw [hh]
    linear_combination he
  have f : 2 * a + 2 * h * b + p ^ 2 = 5 * t ^ 4 + 10 * t ^ 2 + 1 := by
    have he := m.fourth
    rw [g, e] at he
    linear_combination he
  have k : 2 * h * a + 2 * p * b = 6 * t ^ 5 + 20 * t ^ 3 + 6 * t := by
    have he := m.fifth
    rw [f, g] at he
    linear_combination he
  have he := m.sixth
  rw [f, k, ha, hb, hp] at he
  rw [phaseSquare]
  linear_combination -he

theorem phase_live (ht : t * ((t ^ 2 + 2) * (t ^ 2 + 3)) = 0)
    (hc : c ^ 2 = phaseSquare t) : c ≠ 0 := by
  intro he
  have hz : -4 * (t ^ 2) ^ 3 - 3 * (t ^ 2) ^ 2 + 62 * t ^ 2 - 13 = 0 := by
    rw [phaseSquare, he] at hc
    linear_combination -hc
  rcases mul_eq_zero.mp ht with h0 | h0
  · rw [h0] at hz
    exact (by decide : -4 * ((0 : F) ^ 2) ^ 3 - 3 * (0 ^ 2) ^ 2 + 62 * 0 ^ 2 - 13 ≠ 0) hz
  rcases mul_eq_zero.mp h0 with h1 | h1
  · rw [show t ^ 2 = -2 by linear_combination h1] at hz
    exact (by decide : -4 * (-2 : F) ^ 3 - 3 * (-2) ^ 2 + 62 * (-2) - 13 ≠ 0) hz
  · rw [show t ^ 2 = -3 by linear_combination h1] at hz
    exact (by decide : -4 * (-3 : F) ^ 3 - 3 * (-3) ^ 2 + 62 * (-3) - 13 ≠ 0) hz

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
