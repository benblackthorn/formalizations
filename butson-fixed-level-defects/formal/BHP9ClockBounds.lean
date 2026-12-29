module

public import BHP9ClockShift
public import BHP9ClockNeutral
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs

public section

/- We impose only the one-sided bare bounds used by the relative claim.
   The constant supplied by repeated_upper can depend on the fixed q. -/
noncomputable section
namespace BHP9.Clock
open Filter

/-- Power `r^(15/2)` from the fifteen independent real directions. -/
@[expose] def scale (r : ℕ) : ℝ := (r : ℝ)^7 * Real.sqrt (r : ℝ)

/-- Eventual lower bound by a positive multiple of `36^r / √r` for the real dimension. -/
@[expose] def Lower (E : ℕ → ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ r : ℕ in atTop,
    a * (36 : ℝ)^r ≤ Real.sqrt (r : ℝ) * (E r : ℝ)

/-- Eventual upper bound by a constant times `36^r / r^(15/2)` for the joint dimension. -/
@[expose] def Upper (J : ℕ → ℕ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ r : ℕ in atTop,
    scale r * (J r : ℝ) ≤ b * (36 : ℝ)^r

private theorem scale_mono {r s : ℕ} (h : r ≤ s) : scale r ≤ scale s := by
  have e : (r : ℝ) ≤ s := Nat.cast_le.mpr h
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) e 7) (Real.sqrt_le_sqrt e)
    (Real.sqrt_nonneg _) (by positivity)

variable {q : ℕ} [NeZero q] {U I : Type} [Fintype I] [DecidableEq I]

/-- Sum seed eigenspace dimensions over all pairs of Fourier frequency words. -/
@[expose] def repeated (B : U → Matrix I I ℂ) (χ : ZMod q → U → ℂ) (r : ℕ) : ℕ :=
  total r (fun t => mult B (χ t) r)

theorem repeated_upper (B : U → Matrix I I ℂ) (χ : ZMod q → U → ℂ)
    (ht : ∀ t u, χ t u ^ q = 1) (h : Upper (mult B 1)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ r : ℕ in atTop,
      scale r * (repeated B χ r : ℝ) ≤ b * (((q^r)^2 : ℕ) : ℝ) * (36 : ℝ)^r := by
  have qp : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  let sh := fun t : ZMod q => shift B (χ t) qp (ht t)
  let d := fun t : ZMod q => Classical.choose (sh t)
  let c := ∑ t : ZMod q, d t
  have bound (t : ZMod q) : d t ≤ c :=
    Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  obtain ⟨b, hb, hbase⟩ := h
  obtain ⟨n, hn⟩ := eventually_atTop.mp hbase
  refine ⟨b * (36 : ℝ)^c, by positivity, eventually_atTop.mpr ⟨n, ?_⟩⟩
  intro r hr
  have each (t : ZMod q) :
      scale r * (mult B (χ t) r : ℝ) ≤ b * (36 : ℝ)^c * (36 : ℝ)^r := by
    have le : r ≤ r + d t := Nat.le_add_right _ _
    have inc : r + d t ≤ r + c := by
      have h := bound t
      omega
    have hd : mult B (χ t) r ≤ mult B 1 (r + d t) := Classical.choose_spec (sh t) r
    calc
      _ ≤ scale (r + d t) * (mult B 1 (r + d t) : ℝ) :=
        mul_le_mul (scale_mono le) (Nat.cast_le.mpr hd) (by positivity)
          (by unfold scale; positivity)
      _ ≤ b * (36 : ℝ)^(r + d t) := hn _ (hr.trans le)
      _ ≤ b * (36 : ℝ)^(r + c) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) inc) hb.le
      _ = _ := by rw [pow_add]; ring
  unfold repeated total
  change scale r * (Nat.castRingHom ℝ) (∑ x : Pair q r, mult B (χ (tag x)) r) ≤ _
  rw [map_sum, Finset.mul_sum]
  calc
    _ ≤ ∑ _ : Pair q r, b * (36 : ℝ)^c * (36 : ℝ)^r :=
      Finset.sum_le_sum (fun x _ => each (tag x))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, size, nsmul_eq_mul]; ring

theorem relative {E realClock : ℕ → ℕ} (h : Lower E)
    (floor : ∀ r, (q^r)^2 * E r ≤ q * realClock r)
    {jointClock : ℕ → ℕ} (upper : ∃ b : ℝ, 0 < b ∧ ∀ᶠ r : ℕ in atTop,
      scale r * (jointClock r : ℝ) ≤ b * (((q^r)^2 : ℕ) : ℝ) * (36 : ℝ)^r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, (r : ℝ)^7 * (jointClock r : ℝ) ≤ C * (realClock r : ℝ) := by
  have qp : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨a, ha, he⟩ := h
  obtain ⟨b, hb, hj⟩ := upper
  refine ⟨b * (q : ℝ) / a, by positivity, ?_⟩
  have one : ∀ᶠ r : ℕ in atTop, 1 ≤ r := eventually_atTop.mpr ⟨1, fun _ h => h⟩
  filter_upwards [he, hj, one] with r er jr hr
  have rp : 0 < (r : ℝ) := Nat.cast_pos.mpr (show 0 < r from hr)
  have sp : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr rp
  let W : ℝ := (((q^r)^2 : ℕ) : ℝ)
  have wp : 0 ≤ W := by unfold W; positivity
  have f : W * (E r : ℝ) ≤ (q : ℝ) * (realClock r : ℝ) := by
    have d : (((q^r)^2 * E r : ℕ) : ℝ) ≤ ((q * realClock r : ℕ) : ℝ) := Nat.cast_le.mpr (floor r)
    simpa only [W, Nat.cast_mul] using d
  rw [div_mul_eq_mul_div₀]
  apply (le_div_iff₀ ha).mpr
  apply (mul_le_mul_iff_right₀ sp).mp
  calc
    _ = a * (scale r * (jointClock r : ℝ)) := by unfold scale; ring
    _ ≤ a * (b * W * (36 : ℝ)^r) := mul_le_mul_of_nonneg_left jr ha.le
    _ = b * W * (a * (36 : ℝ)^r) := by ring
    _ ≤ b * W * (Real.sqrt (r : ℝ) * (E r : ℝ)) :=
      mul_le_mul_of_nonneg_left er (mul_nonneg hb.le wp)
    _ = b * Real.sqrt (r : ℝ) * (W * (E r : ℝ)) := by ring
    _ ≤ b * Real.sqrt (r : ℝ) * ((q : ℝ) * (realClock r : ℝ)) :=
      mul_le_mul_of_nonneg_left f (mul_nonneg hb.le sp.le)
    _ = _ := by ring

end BHP9.Clock
end
