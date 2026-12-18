module

public import ConductorDescent.SmallNorm.TernaryRatio

/-!
# Normalizing a matching by one cubic factor

Multiplying every coefficient by the same third root lets
the first occupied source carry coefficient one. For the
chosen ratio of the first two representatives, the first
source already has that coefficient.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Ten.Fibre

variable {k m l : ℕ} {H : ℕ → ℂ} {q z w : ℂ}

/-- First occupied source of a matching, with value three for an empty matching. -/
@[expose]
def firstSlot (l : ℕ) :=
  if slot l 0 < 12 then 0 else if slot l 1 < 12 then 1 else if slot l 2 < 12 then 2 else 3

/-- Cubic exponent at the first occupied source, or zero for the empty matching. -/
@[expose]
def leading (l : ℕ) := slot l (firstSlot l) % 3

private theorem normalize (h : Allowed m l) :
    ∃ v, v < 13 ^ 4 ∧ Allowed m v ∧ leading v = 0 ∧ ∃ d : Fin 3,
      ∀ i j, i < 4 → j < 4 → (arc v i j : ZMod 7) = 2 ^ d.val * arc l i j := by
  let d : Fin 3 := ⟨(3 - leading l) % 3, by omega⟩
  let f (i : ℕ) : Fin 3 := ⟨(d.val + slot l i) % 3, by omega⟩
  obtain ⟨v, bound, ok, val⟩ := recolour h f
  have same (i : ℕ) (hi : i < 4) : slot v i < 12 ↔ slot l i < 12 := by
    rw [val i hi]
    split_ifs <;> omega
  have first : firstSlot v = firstSlot l := by
    simp only [firstSlot, same 0 (by decide), same 1 (by decide), same 2 (by decide)]
  have small : firstSlot l < 4 := by unfold firstSlot; split_ifs <;> decide
  refine ⟨v, bound, ok, ?_, d, ?_⟩
  · rw [leading, first, val _ small]
    have zero : (f (firstSlot l)).val = 0 := by simp only [f, d, leading]; omega
    split_ifs <;> omega
  intro i j hi hj
  rw [arc, arc, val i hi]
  by_cases use : slot l i < 12
  · rw [ite_eq_left use, show (3 * (slot l i / 3) + (f i).val) / 3 = slot l i / 3 by omega,
      show (3 * (slot l i / 3) + (f i).val) % 3 = (f i).val by omega]
    split
    · rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
        pow_eq_pow_mod (d.val + slot l i % 3) two_cube,
        show (d.val + slot l i % 3) % 3 = (f i).val by simp only [f]; omega]
    simp
  rw [ite_eq_right use, ite_eq_right (by omega : 12 / 3 ≠ j),
    ite_eq_right (by omega : slot l i / 3 ≠ j)]
  simp

/-- The lists already used at order ten, with a normalization on the free list. -/
@[expose]
def routes (m : ℕ) (forced : Bool) :=
  ((List.range (routeCount m forced)).map (route forced)).filter (fun l =>
    forced || leading l == 0)

theorem on_list {forced : Bool} (pos : 1 ≤ m) (small : m ≤ 4) (bound : l < 13 ^ 4)
    (ok : Allowed m l) (mark : forced = true → slot l 0 = 3)
    (low : forced = false → leading l = 0) : l ∈ routes m forced := by
  obtain ⟨lt, eq⟩ := found pos small bound ok mark
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, List.mem_range.mpr lt, eq⟩, ?_⟩
  cases forced
  · simp [low]
  rfl

theorem listed_colours (b : Bases k m (fun i => H i ^ 5)) (rootQ : q ∈ roots k)
    (far : q ^ 15 ≠ 1) (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3)
    (forced : Bool) (anchor : forced = true → 1 < m ∧ q = H 0 / H 1) :
    ∃ l ∈ routes m forced, ∃ d : Fin 3, ∀ i j, i < m → j < m →
      (arc l i j : ZMod 7) = 2 ^ d.val * evaluateAt q z w mask (H i / H j) := by
  obtain ⟨l, bound, ok, eq⟩ := coloured b rootQ far hz hw
  cases forced
  · obtain ⟨v, high, good, first, d, scale⟩ := normalize ok
    refine ⟨v, on_list b.pos b.bound high good (by simp) (fun _ => first), d, ?_⟩
    intro i j hi hj
    rw [scale _ _ (hi.trans_le b.bound) (hj.trans_le b.bound), eq i j hi hj]
  have a := anchor rfl
  have h := eq 0 1 b.pos a.1
  rw [← a.2, evaluate_self (letter_ne_zero b.odd.pos.ne' rootQ) hz hw] at h
  have force : slot l 0 = 3 := by
    have criterion : ∀ v : Fin 13,
        ((if v.val / 3 = 1 then 2 ^ (v.val % 3) else 0 : ℕ) : ZMod 7) = 1 →
        v.val = 3 := by decide
    exact criterion ⟨slot l 0, Nat.mod_lt _ (by decide)⟩ h
  refine ⟨l, on_list b.pos b.bound bound ok (fun _ => force) (by simp), 0, ?_⟩
  simpa only [Fin.val_zero, pow_zero, one_mul] using eq

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
