module

public import ConductorDescent.Applications.SoloCounts

/-!
# All choices of the prescribed negative sites

Group subsets by membership of the last position. The low
part omits that position, while the high part includes it.
The recursion counts and encodes the same choices.
-/

public section

namespace ConductorDescent.Solo

open Motion Refinement DigitCheck

/-- Number of k-element parts of an n-element list. -/
@[expose]
def weightCard : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => weightCard n k + if k = 0 then 0 else weightCard n (k - 1)

/-- Each bit position records one subset and i denotes a site. -/
@[expose]
def chooseMask : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, k, i =>
    chooseMask n k i ||| ((if k = 0 then 0
      else if i = n then DigitCheck.mask (weightCard n (k - 1))
      else chooseMask n (k - 1) i) <<< weightCard n k)

variable {n k i j p : ℕ} {M A : ℕ → Bool}

private theorem no_site (hi : n ≤ i) : chooseMask n k i = 0 := by
  induction n generalizing k with
  | zero => rw [chooseMask]
  | succ n ih =>
    rw [chooseMask, ite_eq_right (show ¬i = n by omega)]
    simp [ih (by omega)]

private theorem above (hp : weightCard n k ≤ p) : (chooseMask n k i).testBit p = false := by
  induction n generalizing k p with
  | zero => simp [chooseMask]
  | succ n ih =>
    rw [weightCard] at hp
    have hl : weightCard n k ≤ p := by omega
    rw [chooseMask, Nat.testBit_or, ih hl, Bool.false_or, Nat.testBit_shiftLeft]
    split
    · simp
    · next hk =>
      rw [ite_eq_right hk] at hp
      split
      · rw [DigitCheck.mask, Nat.testBit_two_pow_sub_one]
        simp [show ¬p - weightCard n k < weightCard n (k - 1) by omega]
      rw [ih (show weightCard n (k - 1) ≤ p - weightCard n k by omega)]
      simp

theorem choose_low (hp : p < weightCard n k) :
    (chooseMask (n + 1) k i).testBit p = (chooseMask n k i).testBit p := by
  rw [chooseMask, Nat.testBit_or, Nat.testBit_shiftLeft]
  simp [hp.not_ge]

theorem choose_high (hp : p < weightCard n k) :
    (chooseMask (n + 1) (k + 1) i).testBit (weightCard n (k + 1) + p) =
      if i = n then true else (chooseMask n k i).testBit p := by
  rw [chooseMask, Nat.testBit_or, above (Nat.le_add_right _ _), Nat.testBit_shiftLeft]
  by_cases hi : i = n <;> simp [hi, DigitCheck.mask, Nat.testBit_two_pow_sub_one, hp]

theorem index_lt (hi : i < n) (hm : M i = true) : count M i < count M n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl | rfl
    · exact lt_of_lt_of_le (ih hl) (Nat.le_add_right _ _)
    simp [hm]

theorem coverage (ha : ∀ i < n, A i = true → M i = true) :
    ∃ p < weightCard (count M n) (count A n), ∀ i < n, M i = true →
      (chooseMask (count M n) (count A n) (count M i)).testBit p = A i := by
  induction n with
  | zero => exact ⟨0, by simp [count, weightCard], fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨p, hp, hh⟩ := ih (fun i hi => ha i (by omega))
    rw [count, count]
    cases hm : M n
    · have hn := mt (ha n (Nat.lt_succ_self _)) (by simp [hm])
      simp only [Bool.eq_false_iff.mpr hn, Bool.toNat_false, Nat.add_zero]
      refine ⟨p, hp, fun i hi hi' => hh i ?_ hi'⟩
      exact lt_of_le_of_ne (Nat.le_of_lt_succ hi) (by intro he; simp [he, hm] at hi')
    cases hn : A n
    · simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
      refine ⟨p, by rw [weightCard]; omega, fun i hi hi' => ?_⟩
      rw [choose_low hp]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl | rfl
      · exact hh _ hl hi'
      rw [no_site le_rfl, Nat.zero_testBit, hn]
    simp only [Bool.toNat_true]
    refine ⟨weightCard (count M n) (count A n + 1) + p, ?_, fun i hi hi' => ?_⟩
    · simp [weightCard, hp]
    rw [choose_high hp]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl | rfl
    · rw [ite_eq_right (index_lt hl hi').ne]
      exact hh _ hl hi'
    rw [ite_eq_left rfl, hn]

end ConductorDescent.Solo
