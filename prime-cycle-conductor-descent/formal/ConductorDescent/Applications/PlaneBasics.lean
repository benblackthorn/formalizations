module

public import ConductorDescent.Applications.PlaneMasks

/-!
# Reading a simultaneous test

Every choice of four digits has an index below 10000. Testing
that bit reads the predicate on its selected digit. These masks
supply the four digit projections used in the sparse scan.
-/

public section

namespace ConductorDescent.Plane

variable {m t n : ℕ}

theorem anyBit_iff {f : ℕ → ℕ} :
    (anyBit f n).testBit t = true ↔ ∃ i < n, (f i).testBit t = true := by
  induction n with
  | zero => simp [anyBit]
  | succ n ih =>
    rw [anyBit, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, he⟩ | he)
      · exact ⟨i, by omega, he⟩
      exact ⟨n, Nat.lt_succ_self _, he⟩
    rintro ⟨i, hi, he⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact Or.inl ⟨i, h, he⟩
    exact Or.inr he

theorem all_bit (ht : t < 10000) : all.testBit t = true := by
  unfold all
  exact (Nat.testBit_two_pow_sub_one 10000 t).trans (decide_eq_true ht)

theorem omit_iff {x y : ℕ} (ht : t < 10000) :
    (omitBits x y).testBit t = true ↔ x.testBit t = true ∧ ¬ y.testBit t = true := by
  rw [omitBits, Nat.testBit_and, Nat.testBit_xor, all_bit ht]
  cases x.testBit t <;> cases y.testBit t <;> decide

private theorem block {f : ℕ → ℕ} (hn : 0 < n)
    (hf : ∀ i < 10, ∀ k, (f i).testBit k = true → k < n) :
    (anyBit (fun i => f i <<< (n * i)) 10).testBit t = true ↔
      t < n * 10 ∧ (f (t / n)).testBit (t % n) = true := by
  rw [anyBit_iff]
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, ht, he⟩
    have hl := hf i hi _ he
    obtain ⟨h₁, h₂⟩ := (Nat.div_mod_unique hn).mpr
      (show t - n * i + n * i = t ∧ t - n * i < n from ⟨by omega, hl⟩)
    rw [h₁, h₂]
    refine ⟨?_, he⟩
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hn, h₁]
    exact hi
  rintro ⟨ht, he⟩
  have hl := Nat.mod_add_div t n
  refine ⟨t / n, (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [Nat.mul_comm]), by omega, ?_⟩
  rwa [show t - n * (t / n) = t % n by omega]

private theorem column_block (n : ℕ) (hn : 0 < n) (p : ℕ → Bool) (t : ℕ) :
    (anyBit (fun i => if p i then (2 ^ n - 1) <<< (n * i) else 0) 10).testBit t = true ↔
      t < n * 10 ∧ p (t / n % 10) = true := by
  have he (i : ℕ) : (if p i then (2 ^ n - 1) <<< (n * i) else 0) =
      (if p i then 2 ^ n - 1 else 0) <<< (n * i) := by
    split <;> simp
  simp only [he]
  have hb (i : ℕ) (_ : i < 10) (k : ℕ) :
      ((if p i then 2 ^ n - 1 else 0) : ℕ).testBit k = true → k < n := by
    split <;> simp [Nat.testBit_two_pow_sub_one]
  rw [block hn hb]
  refine and_congr_right fun ht => ?_
  rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hn).mpr (by rwa [Nat.mul_comm]))]
  split <;> simp_all only [Nat.testBit_two_pow_sub_one, Nat.mod_lt t hn,
    decide_true, Nat.zero_testBit, Bool.false_eq_true]

private theorem extend {p : ℕ → Bool} (hn : 0 < n)
    (hm : ∀ k, m.testBit k = true ↔ k < n ∧ p k = true)
    (hp : ∀ t, p (t % n) = p t) :
    ∀ k, (copies n m).testBit k = true ↔ k < n * 10 ∧ p k = true := by
  intro k
  rw [copies, block hn (f := fun _ => m) (fun _ _ _ h => ((hm _).mp h).1),
    hm, hp, and_iff_right (Nat.mod_lt _ hn)]

theorem plane_iff {j : ℕ} (hj : j < 4) (p : ℕ → Bool) :
    (plane j p).testBit t = true ↔ t < 10000 ∧ p (digit t j) = true := by
  have h₀ := column_block (10 ^ j) (Nat.pow_pos (by decide)) p
  have h₁ (v : ℕ) (hv : 10 * 10 ^ j ∣ v) (x : ℕ) :
      p (x % v / 10 ^ j % 10) = p (x / 10 ^ j % 10) := by
    obtain ⟨a, rfl⟩ := hv
    rw [Nat.mul_right_comm, Nat.mod_mul_left_div_self, Nat.mod_mul_right_mod]
  unfold plane digit
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · have h₂ := extend (by decide) h₀ (h₁ _ (by decide))
    have h₃ := extend (by decide) h₂ (h₁ _ (by decide))
    exact extend (by decide) h₃ (h₁ _ (by decide)) t
  · have h₂ := extend (by decide) h₀ (h₁ _ (by decide))
    exact extend (by decide) h₂ (h₁ _ (by decide)) t
  · exact extend (by decide) h₀ (h₁ _ (by decide)) t
  exact h₀ t

end ConductorDescent.Plane
