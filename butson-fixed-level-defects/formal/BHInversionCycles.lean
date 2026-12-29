module

public import BHSecantCountsStatement

import BHSecantCounts
import BHT10PairLabels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Away from the centre and two exceptional points the coordinate
`c / (x - c)` advances by two. Thus three representatives suffice, and
the parity of the noncentral count forces three distinct cycles. -/

public section

namespace Butson.Secant

open Equiv.Perm

variable {p : ℕ} [Fact p.Prime]

/-- The cycle containing an input of the inversion return. -/
private def orbit (c x : ZMod p) : Cycles (Equiv.inv (ZMod p)) c :=
  Quotient.mk _ x

private theorem orbit_return (c x : ZMod p) :
    orbit c (rho (Equiv.inv (ZMod p)) c x) = orbit c x :=
  Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl _ _))

/-- At zero the coordinate reflections cancel at every input. -/
theorem inversion_cycles_zero : b (Equiv.inv (ZMod p)) 0 = p := by
  have injective : Function.Injective (orbit (0 : ZMod p)) := by
    intro x y h
    have same : (rho (Equiv.inv (ZMod p)) 0).SameCycle x y := Quotient.exact h
    apply same.eq_of_left
    change rho (Equiv.inv (ZMod p)) 0 x = x
    simp [rho_apply]
  apply le_antisymm (cycles_le _ _)
  have count := Nat.card_le_card_of_injective _ injective
  rwa [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at count

private theorem advance {c x : ZMod p} (hc : c ≠ 0) (hx : x ≠ 0)
    (ne : x ≠ c) (h2 : 2 * x ≠ c) :
    c / (rho (Equiv.inv (ZMod p)) c x - c) = c / (x - c) + 2 := by
  have hn := sub_ne_zero.mpr h2
  have hd := sub_ne_zero.mpr ne
  have r : 2 * c⁻¹ - x⁻¹ = (2 * x - c) / (c * x) := by
    field_simp
  have d : 2 * c - (c * x) / (2 * x - c) - c = c * (x - c) / (2 * x - c) := by
    field_simp
    ring
  rw [rho_apply, Equiv.inv_symm, Equiv.inv_apply, r, inv_div, d]
  field_simp
  ring

private theorem covered (two : (2 : ZMod p) ≠ 0) {c : ZMod p} (hc : c ≠ 0)
    (n : ℕ) (x : ZMod p) (h : c / (x - c) + (n : ZMod p) * 2 = 0) :
    orbit c x = orbit c c ∨ orbit c x = orbit c 0 ∨ orbit c x = orbit c (c / 2) := by
  induction n generalizing x with
  | zero =>
    by_cases ne : x = c
    · exact Or.inl (congrArg (orbit c) ne)
    have bad := div_ne_zero hc (sub_ne_zero.mpr ne)
    simp [bad] at h
  | succ n ih =>
    by_cases ne : x = c
    · exact Or.inl (congrArg (orbit c) ne)
    by_cases hx : x = 0
    · exact Or.inr (Or.inl (congrArg (orbit c) hx))
    by_cases hd : 2 * x = c
    · have e : x = c / 2 := (eq_div_iff two).mpr ((mul_comm _ _).trans hd)
      exact Or.inr (Or.inr (congrArg (orbit c) e))
    rw [← orbit_return c x]
    apply ih
    rw [advance hc hx ne hd]
    rw [Nat.cast_succ] at h
    exact Eq.trans (by ring) h

private theorem at_most_three (hp : 5 ≤ p) {c : ZMod p} (hc : c ≠ 0) :
    b (Equiv.inv (ZMod p)) c ≤ 3 := by
  classical
  have two : (2 : ZMod p) ≠ 0 := BHT10.Physical.oddPrime (by omega)
  let Q := Cycles (Equiv.inv (ZMod p)) c
  let := Fintype.ofFinite Q
  have all : (Finset.univ : Finset Q) ⊆ {orbit c c, orbit c 0, orbit c (c / 2)} := by
    intro q _
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    simp only [Finset.mem_insert, Finset.mem_singleton]
    apply covered two hc (-(c / (x - c)) / 2).val x
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ two, add_neg_cancel]
  change Nat.card Q ≤ 3
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact (Finset.card_le_card all).trans Finset.card_le_three

/-- At a nonzero centre the central cycle and two others exhaust the field. -/
theorem inversion_cycles_ne (hp : 5 ≤ p) {c : ZMod p} (hc : c ≠ 0) :
    b (Equiv.inv (ZMod p)) c = 3 := by
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have parity := Nat.even_iff.mp (even_noncentral (Equiv.inv (ZMod p)) c odd)
  have bound := at_most_three hp hc
  have lower := index_lt_cycles (Equiv.inv (ZMod p)) c
  have pos : 0 < m (Equiv.inv (ZMod p)) c := Subgroup.index_pos
  omega

end Butson.Secant
