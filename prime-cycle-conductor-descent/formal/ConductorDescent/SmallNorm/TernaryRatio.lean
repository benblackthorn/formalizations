module

public import ConductorDescent.SmallNorm.TernaryClasses

/-!
# Cubic coefficients on the directed edges

For a fixed ratio modulo the fifteenth roots, each source class
has at most one target. Take the fifth powers of the class
representatives and the ratio to select these directed edges.
On the selected edges, all coefficients of our exterior form
are third roots in the field of seven elements.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Ten.Fibre

variable {k m l i j : ℕ} {H : ℕ → ℂ} {q z w x : ℂ}

/-- Five coefficients 1, 1, 1, 2 and 2 with sum zero modulo seven. -/
@[expose]
def mask : Mask := ![1, 1, 1, 2, 2]

theorem mask_sum : ∑ i, mask i = 0 := by decide +kernel

theorem two_cube : (2 : ZMod 7) ^ 3 = 1 := by decide

theorem evaluate_self (hq : q ≠ 0) (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3) :
    evaluateAt q z w mask q = 1 := by
  simpa only [Fin.val_zero, pow_zero, mul_one, show mask 0 = 1 from rfl] using
    evaluate_hit hq hz hw mask 0 0

theorem evaluate_power (hq : q ≠ 0) (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3)
    (eq : x ^ 15 = q ^ 15) : ∃ e : Fin 3, evaluateAt q z w mask x = 2 ^ e.val := by
  have h : (x / q) ^ 15 = 1 := by rw [div_pow, eq, div_self (pow_ne_zero _ hq)]
  obtain ⟨a, b, ha, hb, p⟩ := split_fifteen h hz hw
  have e : x = q * z ^ a * w ^ b := by rw [mul_assoc, p, mul_div_cancel₀ _ hq]
  have all : ∀ a : Fin 5, ∀ b : Fin 3, ∃ e : Fin 3,
      mask a * 2 ^ b.val = (2 : ZMod 7) ^ e.val := by decide
  rw [e, evaluate_hit hq hz hw mask ⟨a, ha⟩ ⟨b, hb⟩]
  exact all ⟨a, ha⟩ ⟨b, hb⟩

theorem evaluate_times (hq : q ≠ 0) (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3)
    (r : ℕ) : evaluateAt q z w mask (x * w ^ r) = evaluateAt q z w mask x * 2 ^ r := by
  by_cases eq : x ^ 15 = q ^ 15
  · have h : (x / q) ^ 15 = 1 := by rw [div_pow, eq, div_self (pow_ne_zero _ hq)]
    obtain ⟨a, b, ha, hb, p⟩ := split_fifteen h hz hw
    have e : x = q * z ^ a * w ^ b := by rw [mul_assoc, p, mul_div_cancel₀ _ hq]
    let u : Fin 3 := ⟨(b + r) % 3, Nat.mod_lt _ (by decide)⟩
    rw [e, evaluate_hit hq hz hw mask ⟨a, ha⟩ ⟨b, hb⟩,
      mul_assoc, ← pow_add, ← mod_power hw, evaluate_hit hq hz hw mask ⟨a, ha⟩ u,
      mul_assoc, ← pow_add, pow_eq_pow_mod (b + r) two_cube]
  have ne : (x * w ^ r) ^ 15 ≠ q ^ 15 := by
    rw [mul_pow, letter_of_dvd (by decide : 3 ∣ 15) (letter_pow hw.pow_eq_one), mul_one]
    exact eq
  rw [evaluate_miss hz hw mask ne, evaluate_miss hz hw mask eq, zero_mul]

/-- The target is read by ignoring the cubic coefficient. Slot 12 means no edge. -/
theorem selected (b : Bases k m (fun i => H i ^ 5))
    (s : Selection m (fun i => H i ^ 5) (q ^ 5) l) (hi : i < m) (hj : j < m) :
    slot l i / 3 = j ↔ (H i / H j) ^ 15 = q ^ 15 := by
  have nz : H j ^ 5 ≠ 0 := b.ne hj
  have nj : H j ≠ 0 := fun e => nz (by simp [e])
  rw [div_pow, div_eq_iff (pow_ne_zero _ nj)]
  constructor
  · intro t
    have e := (s _ _ (slot l i % 3) hi hj (by omega)).mp (by omega)
    have f := congrArg (· ^ 3) e
    rw [mul_pow, period_cube, mul_one, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at f
    exact f
  intro eq
  have h : (q ^ 5 * H j ^ 5 / H i ^ 5) ^ 3 = 1 := by
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show 5 * 3 = 15 from rfl, ← eq,
      div_self (pow_ne_zero _ (show H i ≠ 0 from fun e => b.ne hi (by simp [e])))]
  obtain ⟨a, ha, p⟩ := prim.eq_pow_of_pow_eq_one h
  have f := (s _ _ _ hi hj ha).mpr (by rw [p, mul_div_cancel₀ _ (b.ne hi)])
  omega

/-- Cubic edge coefficient between classes 0–3, zero off the matching. -/
@[expose]
def arc (l i j : ℕ) := if slot l i / 3 = j then 2 ^ (slot l i % 3) else 0

theorem recolour (s : Allowed m l) (f : ℕ → Fin 3) :
    ∃ v, v < 13 ^ 4 ∧ Allowed m v ∧ ∀ i, i < 4 →
      slot v i = if slot l i < 12 then 3 * (slot l i / 3) + (f i).val else 12 := by
  let a (i : Fin 4) := if slot l i.val < 12 then
    3 * (slot l i.val / 3) + (f i.val).val else 12
  have bound (i : Fin 4) : a i < 13 := by unfold a; split_ifs <;> omega
  let v := number 13 a
  have at_i (i : Fin 4) : slot v i.val = a i := read_number bound i
  have code (i : Fin 4) : (slot v i.val < 12 ↔ slot l i.val < 12) ∧
      slot v i.val / 3 = slot l i.val / 3 := by
    have small : slot l i.val < 13 := Nat.mod_lt _ (by decide)
    rw [at_i]
    unfold a
    split_ifs <;> omega
  refine ⟨v, number_lt bound, ⟨?_, ?_, ?_⟩, fun i hi => at_i ⟨i, hi⟩⟩
  · intro i
    rw [(code i).1, (code i).2]
    exact s.1 i
  · intro i j
    rw [(code i).1, (code i).2, (code j).1, (code j).2]
    exact s.2.1 _ _
  obtain ⟨i, hi⟩ := s.2.2
  exact ⟨i, by rw [at_i]; simp [a, hi]⟩

theorem coloured (b : Bases k m (fun i => H i ^ 5))
    (rootQ : q ∈ roots k) (far : q ^ 15 ≠ 1) (hz : IsPrimitiveRoot z 5)
    (hw : IsPrimitiveRoot w 3) :
    ∃ v, v < 13 ^ 4 ∧ Allowed m v ∧ ∀ i j, i < m → j < m →
      (arc v i j : ZMod 7) = evaluateAt q z w mask (H i / H j) := by
  have nz := letter_ne_zero b.odd.pos.ne' rootQ
  obtain ⟨l, _, ok, s⟩ := selection b (letter_pow (j := 5) rootQ)
    (by rw [← pow_mul]; exact far)
  have coeff (i : ℕ) : ∃ e : Fin 3, ∀ j, i < m → j < m → slot l i / 3 = j →
      evaluateAt q z w mask (H i / H j) = 2 ^ e.val := by
    by_cases h : i < m ∧ slot l i / 3 < m
    · obtain ⟨e, he⟩ := evaluate_power nz hz hw ((selected b s h.1 h.2).mp rfl)
      exact ⟨e, by rintro j _ _ rfl; exact he⟩
    exact ⟨0, by intros; omega⟩
  choose f hf using coeff
  obtain ⟨v, bound, used, get⟩ := recolour ok f
  refine ⟨v, bound, used, fun i j hi hj => ?_⟩
  have small := hi.trans_le b.bound
  have lim : slot l i < 13 := Nat.mod_lt _ (by decide)
  have jm := hj.trans_le b.bound
  rw [arc, get i small]
  by_cases t : slot l i / 3 = j
  · rw [hf i j hi hj t, ite_eq_left (by omega : slot l i < 12),
      ite_eq_left (by omega : (3 * (slot l i / 3) + (f i).val) / 3 = j),
      show (3 * (slot l i / 3) + (f i).val) % 3 = (f i).val by omega, Nat.cast_pow]
    rfl
  rw [evaluate_miss hz hw mask (mt (selected b s hi hj).mpr t)]
  split_ifs <;> first | omega | rfl

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
