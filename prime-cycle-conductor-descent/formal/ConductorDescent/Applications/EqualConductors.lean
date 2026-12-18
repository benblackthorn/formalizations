module

public import ConductorDescent.Statements.ResidueWords
import ConductorDescent.Applications.ExponentDifferences
import ConductorDescent.Applications.RatioOrder
import ConductorDescent.Applications.RootPowers
import ConductorDescent.Applications.TimeInversion
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Equal conductors at length twenty-nine

If all exponent digits on one row vanish, the other word is orthogonal to
all its translates and hence also vanishes. Otherwise each word has two
distinct digits, giving a primitive ratio on both rows.
-/

public section

namespace ConductorDescent

private theorem two_digits_or_zero (u : ResidueWord) (hs : ∑ x, u x ^ 2 = 0) :
    (∃ x y, u x ≠ u y) ∨ ∀ x, u x = 0 := by
  by_cases h : ∃ x y, u x ≠ u y
  · exact Or.inl h
  right
  intro x
  have hu (y) : u y = u x := Classical.byContradiction (fun hne => h ⟨y, x, hne⟩)
  have hh : ∑ _y : CyclicTime 29, u x ^ 2 = 0 := by
    rw [← hs]
    exact Fintype.sum_congr _ _ (fun y => by rw [hu y])
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  have hc : Fintype.card (CyclicTime 29) = 29 := by simp [CyclicTime, ZMod.card]
  rw [hc] at hh
  exact (by decide : ∀ z : ZMod 5, (29 : ℕ) * z ^ 2 = 0 → z = 0) _ hh

private theorem lower_alphabet {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (5 ^ (n + 1)))
    {W : CyclicTime 29 → ℂ} (e : CyclicTime 29 → Fin (5 ^ (n + 1)))
    (he : ∀ x, W x = ζ ^ (e x).val) (hz : ∀ x, ((e x).val : ZMod 5) = 0) :
    IsRow (5 ^ n) W := by
  intro x
  obtain ⟨r, hr⟩ := (ZMod.natCast_eq_zero_iff _ _).mp (hz x)
  change W x ^ (5 ^ n) = 1
  rw [he, hr, ← pow_mul, Nat.mul_right_comm, ← pow_succ', pow_mul, hζ.pow_eq_one, one_pow]

private theorem one_level {n : ℕ} {A B : CyclicTime 29 → ℂ}
    (h : (A, B) ∈ normalizedPairs (5 ^ (n + 1)) (CyclicTime 29)) :
    (A, B) ∈ normalizedPairs (5 ^ n) (CyclicTime 29) ∨
      (rowConductor A = 5 ^ (n + 1) ∧ rowConductor B = 5 ^ (n + 1)) := by
  have hζ := Complex.isPrimitiveRoot_exp (5 ^ (n + 1)) (pow_ne_zero _ (by decide))
  obtain ⟨e, he⟩ := row_exponents hζ h.1.1
  obtain ⟨f, hf⟩ := row_exponents hζ h.1.2.1
  let u : ResidueWord := fun x => (e x).val
  let v : ResidueWord := fun x => (f x).val
  have hlag := pooled_digit_autocorrelation hζ h e f he hf
  have ha := row_digit_square_sum hζ h.2.1 (fun x => (e x).val) he
  have hb := row_digit_square_sum hζ h.2.2 (fun x => (f x).val) hf
  have hlow (hu : ∀ x, u x = 0) (hv : ∀ x, v x = 0) :
      (A, B) ∈ normalizedPairs (5 ^ n) (CyclicTime 29) :=
    ⟨⟨lower_alphabet hζ e he hu, lower_alphabet hζ f hf hv, h.1.2.2⟩, h.2⟩
  change ∀ t, (∑ x, u x * u (x * t)) + (∑ x, v x * v (x * t)) = 0 at hlag
  rcases two_digits_or_zero u ha with ⟨x, y, hu⟩ | hu
  · rcases two_digits_or_zero v hb with ⟨z, w, hv⟩ | hv
    · exact Or.inr ⟨conductor_of_distinct_digits hζ e he hu,
        conductor_of_distinct_digits hζ f hf hv⟩
    · exact Or.inl (hlow (zero_of_all_translates u (by simpa [hv] using hlag)) hv)
  · exact Or.inl (hlow hu (zero_of_all_translates v (by simpa [hu] using hlag)))

/-- The two conductors are equal powers of five, and both rows belong to the
alphabet of precisely that order. -/
theorem common_power_at_twenty_nine {a : ℕ} {A B : CyclicTime 29 → ℂ}
    (h : (A, B) ∈ normalizedPairs (5 ^ a) (CyclicTime 29)) :
    ∃ b, 1 ≤ b ∧ b ≤ a ∧ rowConductor A = 5 ^ b ∧ rowConductor B = 5 ^ b ∧
      (A, B) ∈ normalizedPairs (5 ^ b) (CyclicTime 29) := by
  induction a with
  | zero =>
    have hA (x) : A x = 1 := by
      have hx : A x ^ (5 ^ 0) = 1 := h.1.1 x
      simpa using hx
    have hs : rowSum A = -1 := h.2.1
    simp only [rowSum, hA, Finset.sum_const, Finset.card_univ, CyclicTime,
      Fintype.card_multiplicative, ZMod.card, nsmul_eq_mul] at hs
    norm_num at hs
  | succ n ih =>
    rcases one_level h with hlow | ⟨ha, hb⟩
    · obtain ⟨b, hpos, hle, he⟩ := ih hlow
      exact ⟨b, hpos, Nat.le_succ_of_le hle, he⟩
    · exact ⟨n + 1, Nat.succ_pos _, le_rfl, ha, hb, h⟩

end ConductorDescent
