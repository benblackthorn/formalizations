module

public import BHP3ListedRoute
public import BHT4Rotation

import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

/- The raw torsion law separates twelve signed coordinates even after
taking tenth powers. The extra fixed slot detects torsion in one direction. -/
namespace BHP3Rect.Spectrum.Listed
open BHP3CRT.Cubic BHP3CRT.Cubic.Quintic BHP3CRT.Rotations BHT4Rotation

/-- Value of a fixed or moving phase slot from the two triples of roots. -/
@[expose] noncomputable def reading (r w : Fin 3 → ℂ) : Slot → ℂ
  | .fixed => 1
  | .phase b i c => line r w (b,c) i

/-- Laurent monomial in the three entries of a root triple. -/
noncomputable def word (r : Fin 3 → ℂ) (m : Triple) : ℂ :=
  r 0 ^ m 0 * r 1 ^ m 1 * r 2 ^ m 2

theorem one_slot (r w : Fin 3 → ℂ) (x : Slot) :
    word r (coeff x false) * word w (coeff x true) = reading r w x := by
  cases x with
  | fixed => simp [word, coeff, reading]
  | phase b i c =>
    cases b <;> cases c <;> fin_cases i <;> simp +decide [word, coeff, reading, line]

variable {r w : Fin 3 → ℂ}

theorem quotient_word (hr : ∀ i, r i ≠ 0) (x y : Slot) (b : Bool) :
    word r (gap x y b) = word r (coeff x b) / word r (coeff y b) := by
  unfold word gap
  simp only [zpow_sub₀ (hr 0), zpow_sub₀ (hr 1), zpow_sub₀ (hr 2),
    div_eq_mul_inv, mul_inv]
  ring1

theorem reading_ne (hr : ∀ i, r i ≠ 0) (hw : ∀ i, w i ≠ 0) (x : Slot) :
    reading r w x ≠ 0 := by
  cases x with
  | fixed => exact one_ne_zero
  | phase b i c => cases b <;> cases c <;> simp [reading, line, hr, hw]

theorem no_cycle {R S : Label → ℂ} (law : RelationLaw R S)
    (hr : ∀ i, rowOf R i ≠ 0) (hw : ∀ i, rowOf S i ≠ 0)
    {x y : Slot} (k : ℕ) (hk : 0 < k)
    (h : (reading (rowOf R) (rowOf S) x / reading (rowOf R) (rowOf S) y)^k = 1) :
    x = y := by
  apply signed_separation
  let m := gap x y false
  let n := gap x y true
  change (m 0 = m 1 ∧ m 1 = m 2) ∧ (n 0 = n 1 ∧ n 1 = n 2)
  apply (law (m 0) (m 1) (m 2) (n 0) (n 1) (n 2)).mp
  refine ⟨k, hk, ?_⟩
  change (word (rowOf R) (gap x y false) * word (rowOf S) (gap x y true))^k = 1
  have hwrd : word (rowOf R) (gap x y false) * word (rowOf S) (gap x y true) =
      reading (rowOf R) (rowOf S) x / reading (rowOf R) (rowOf S) y := by
    rw [quotient_word hr, quotient_word hw, ← one_slot, ← one_slot]
    simp only [div_eq_mul_inv, mul_inv]
    ring1
  rw [hwrd, h]

theorem slot_inj {R S : Label → ℂ} (law : RelationLaw R S)
    (hr : ∀ i, rowOf R i ≠ 0) (hw : ∀ i, rowOf S i ≠ 0)
    {x y : Slot} (h : (reading (rowOf R) (rowOf S) x)^10 =
      (reading (rowOf R) (rowOf S) y)^10) : x = y := by
  apply no_cycle law hr hw 10 (by decide)
  rw [div_pow, h, div_self (pow_ne_zero _ (reading_ne hr hw y))]

end BHP3Rect.Spectrum.Listed
