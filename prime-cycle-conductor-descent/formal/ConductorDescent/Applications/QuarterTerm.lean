module

public import ConductorDescent.Applications.QuarterBuild

/-!
# Representatives for the signed terms

The contribution of one ordered pair of slots has a
nonnegative representative bounded by the modulus. Hence
the full sum of 144 terms fits in 48 bits.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Grid Pentagon.Positive

/-- Weight of the digit difference for two slots. -/
@[expose]
def coefficient (w : ℕ → ℕ) (x j k i r : ℕ) :=
  w ((letter x j i + 25 - letter x k r)%25)

/-- A nonnegative representative according to the two slot signs. -/
@[expose]
noncomputable def term (x a b i r : ℕ) :=
  if pick a i = pick b r then x else 2^40-x

/-- Sum over all ordered pairs of slots. -/
@[expose]
noncomputable def raw (w : ℕ → ℕ) (x j k a b : ℕ) :=
  total (fun i => total (fun r => term (coefficient w x j k i r) a b i r) 12) 12

private theorem gap (d e : Digit 5) : (d.val+25-e.val)%25 = (d-e).val := by
  revert d e
  decide +kernel

theorem coefficient_eq (w : ℕ → ℕ) (x j k i r : ℕ) :
    coefficient w x j k i r = w (label x j i - label x k r).val := by
  rw [coefficient, ← letter_val, ← letter_val, gap]

private theorem term_cast {v : ℕ} (hv : v < 2^40) (a b i r : ℕ) :
    (term v a b i r : Value) = v * (sign a i : Value) * (sign b r : Value) := by
  have hh : ((2^40-v : ℕ) : Value) = -(v : Value) := by
    rw [Nat.cast_sub hv.le, ZMod.natCast_self, zero_sub]
  unfold term sign
  cases pick a i <;> cases pick b r <;> simp <;> exact hh

theorem raw_eq (w : ℕ → ℕ) (hw : ∀ d : Digit 5, w d.val < 2^40) (x j k a b : ℕ) :
    (raw w x j k a b : Value) =
      scalar w (signed (label x j) (sign a) 12) (signed (label x k) (sign b) 12) := by
  rw [scalar_slots]
  simp only [raw, total_eq, Nat.cast_sum, coefficient_eq, term_cast (hw _), tone]

theorem raw_lt (x j a : ℕ) : raw evenWeight x j j a a < 2^48 := by
  simp only [raw, total_eq, coefficient_eq]
  apply lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ (12*2^40) ?_)
  · rw [Finset.card_range, smul_eq_mul]; decide
  intro i _
  apply le_trans (Finset.sum_le_card_nsmul _ _ (2^40) ?_)
  · rw [Finset.card_range, smul_eq_mul]
  intro r _
  unfold term
  split
  · exact (even_lt _).le
  exact Nat.sub_le _ _

end ConductorDescent.Pentagon.Quarter
