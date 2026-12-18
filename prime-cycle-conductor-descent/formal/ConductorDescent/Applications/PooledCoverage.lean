module

public import ConductorDescent.Applications.PooledCodes
public import Mathlib.Data.Finset.Card
import ConductorDescent.Applications.PlaneRead

/-!
# Choosing representatives for the positive classes

The weight bound sends the actual support to a bit in the sparse
mask. Reading the cover at this bit recovers the same support
because its twelve digits are determined by the code.
-/

public section

namespace ConductorDescent.Pooled

variable {x y : List ℕ} {n k m : ℕ}

theorem regular_at (h : x ∈ catalog) :
    x.Nodup ∧ x.length ≤ 5 ∧ ∀ i ∈ x, 0 < i ∧ i ≤ 12 := by
  have he := List.all_eq_true.mp regular x h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
  exact ⟨he.1.1, he.1.2, he.2⟩

theorem scale_pos (hm : m ∈ units) {i : ℕ} (hi : 0 < i) (hb : i ≤ 12) :
    0 < scale m i ∧ scale m i ≤ 12 := by
  have ht : ∀ m : Fin 13, m.val ∈ units → ∀ i : Fin 13, 0 < i.val →
      0 < scale m.val i.val ∧ scale m.val i.val ≤ 12 := by decide
  have hu : ∀ a ∈ units, a < 13 := by
    simp [units]
  exact ht ⟨m, hu m hm⟩ hm ⟨i, by omega⟩ hi

private theorem code_lt (x : List ℕ) (n : ℕ) : code x n < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [code, Nat.pow_succ]
    split <;> omega

private theorem same_code (h : ∀ i, 0 < i → i ≤ n → (i ∈ x ↔ i ∈ y)) :
    code x n = code y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [code, code, ih (fun i hi hb => h i hi (by omega))]
    simp only [h (n + 1) (by omega) le_rfl]

private theorem recover (h : code x n = code y n) :
    ∀ i, 0 < i → i ≤ n → (i ∈ x ↔ i ∈ y) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hx := code_lt x n
    have hy := code_lt y n
    rw [code, code] at h
    have he : n + 1 ∈ x ↔ n + 1 ∈ y := by split_ifs at h <;> first | tauto | omega
    intro i hi hb
    by_cases hz : i = n + 1
    · rwa [hz]
    simp only [he] at h
    exact ih (Nat.add_right_cancel h) i hi (by omega)

private theorem selected {S : Finset ℕ} (h : S.card ≤ k) :
    (sparse n k).testBit (code S.toList n) = true := by
  induction n generalizing k S with
  | zero => rw [sparse, code]; decide
  | succ n ih =>
    rw [sparse, code, Nat.testBit_or, Bool.or_eq_true]
    simp only [Finset.mem_toList]
    by_cases hi : n + 1 ∈ S
    · refine Or.inr ?_
      have hs : (S.erase (n + 1)).card ≤ k - 1 := by
        rw [Finset.card_erase_of_mem hi]
        omega
      have hk := Finset.card_pos.mpr ⟨_, hi⟩
      have he : code S.toList n = code (S.erase (n + 1)).toList n := by
        apply same_code
        intro i _ hb
        simp [show i ≠ n + 1 by omega]
      rw [ite_eq_right (by omega : k ≠ 0), ite_eq_left hi, he,
        Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and,
        Nat.add_sub_cancel]
      exact ih hs
    rw [ite_eq_right hi, Nat.add_zero]
    exact Or.inl (ih h)

theorem representative {S : Finset ℕ} (h : S.card ≤ 5)
    (hb : ∀ i ∈ S, 0 < i ∧ i ≤ 12) (hu : ∃ i ∈ S, ¬ 5 ∣ i) :
    ∃ x ∈ catalog, ∃ m ∈ units, S = (x.map (scale m)).toFinset := by
  have hs := selected (n := 12) h
  rw [coverage, Nat.testBit_or, Bool.or_eq_true] at hs
  rcases hs with hs | hs
  · rw [seen, Plane.union_iff] at hs
    obtain ⟨x, hx, he⟩ := hs
    obtain ⟨m, hm, ht⟩ := Plane.union_iff.mp he
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at ht
    refine ⟨x, hx, m, hm, ?_⟩
    ext i
    rw [List.mem_toFinset]
    by_cases hin : 0 < i ∧ i ≤ 12
    · simpa using recover ht.symm i hin.1 hin.2
    refine ⟨fun hi => (hin (hb i hi)).elim, ?_⟩
    intro hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact (hin (scale_pos hm ((regular_at hx).2.2 j hj).1 ((regular_at hx).2.2 j hj).2)).elim
  obtain ⟨z, hz, ht⟩ := Plane.union_iff.mp hs
  obtain ⟨i, hi, hn⟩ := hu
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at ht
  have hm := (recover ht (i := i) (hb i hi).1 (hb i hi).2).mpr (Finset.mem_toList.mpr hi)
  have hw : ∀ w ∈ omitted, ∀ j ∈ w, 5 ∣ j := by simp [omitted]
  exact (hn (hw _ hz i hm)).elim

end ConductorDescent.Pooled
