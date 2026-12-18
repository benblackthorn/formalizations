module

public import ConductorDescent.Applications.DigitCounts
import ConductorDescent.Applications.CycleIndexing

/-!
# Histogram equations at a prime alphabet

For powers of a primitive root of prime order, the corrected histograms
are flat if and only if the two words give a normalized pair.
-/

public section

namespace ConductorDescent

variable {G : Type*} [Fintype G] {p h : ℕ} {ζ : ℂ}

private theorem constant_counts {ι : Type*} [Fintype ι] (hp : p.Prime)
    (hζ : IsPrimitiveRoot ζ p) (hc : Fintype.card ι = h * p) (E : ι → Fin p)
    (hz : ∑ x, ζ ^ (E x).val = 0) (d : Fin p) :
    (∑ x, if E x = d then 1 else 0 : ℕ) = h := by
  have hz' : IsPrimitiveRoot ζ (p ^ (0 + 1)) := by simpa using hζ
  obtain ⟨k, c, f, hr, hf⟩ := prime_power_indexing hp hz'
    (fun x => (E x).val) (fun _ => by simp) hz
  have hk := Fintype.card_congr f
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hc] at hk
  obtain rfl := Nat.mul_right_cancel hp.pos hk
  have hv (i j) : E (f (i, j)) = j := by
    have hi : c i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hr i))
    apply Fin.ext
    simpa only [hi, pow_zero, one_mul, zero_add] using hf i j
  rw [← f.sum_comp, Fintype.sum_prod_type]
  simp [hv]

private theorem count_sum (e : G → Fin p) (d : Fin p) :
    (∑ x, if e x = d then 1 else 0 : ℕ) = digitCount e d := by
  simp only [Finset.sum_boole, Nat.cast_id, digitCount]

variable [NeZero p]

private theorem completed_counts (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p)
    (hc : Fintype.card G + 1 = h * p) (e : G → Fin p)
    (he : rowSum (powerRow ζ e) = -1) (d : Fin p) :
    digitCount e d + (if d = 0 then 1 else 0) = h := by
  let E (x : Option G) := x.elim 0 e
  have hz : ∑ x, ζ ^ (E x).val = 0 := by
    rw [Fintype.sum_option]
    change ζ ^ 0 + rowSum (powerRow ζ e) = 0
    rw [pow_zero, he, add_neg_cancel]
  have h := constant_counts hp hζ (by rwa [Fintype.card_option]) E hz d
  rw [Fintype.sum_option] at h
  rw [← count_sum, add_comm]
  simp only [eq_comm (a := d)]
  exact h

variable [Group G]

private theorem lag_counts (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p)
    (hc : Fintype.card G + 1 = h * p) (e f : G → Fin p) (t : G)
    (ht : autocorrelation (powerRow ζ e) t + autocorrelation (powerRow ζ f) t = -2)
    (d : Fin p) :
    digitCount (differenceWord e t) d + digitCount (differenceWord f t) d +
      (if d = 0 then 2 else 0) = 2 * h := by
  let T (v : G → Fin p) (x : Option G) := x.elim 0 (differenceWord v t)
  let E := Sum.elim (T e) (T f)
  have hz : ∑ x, ζ ^ (E x).val = 0 := by
    rw [power_row_lag hζ, power_row_lag hζ] at ht
    simp only [Fintype.sum_sum_type, Fintype.sum_option, E, Sum.elim_inl, Sum.elim_inr]
    change ζ ^ 0 + rowSum (powerRow ζ (differenceWord e t)) +
      (ζ ^ 0 + rowSum (powerRow ζ (differenceWord f t))) = 0
    rw [add_add_add_comm, ht, pow_zero, one_add_one_eq_two, add_neg_cancel]
  have hc' : Fintype.card (Option G ⊕ Option G) = 2 * h * p := by
    rw [Fintype.card_sum, Fintype.card_option, hc, mul_assoc, two_mul]
  have hh := constant_counts hp hζ hc' E hz d
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at hh
  change (if (0 : Fin p) = d then 1 else 0) +
    (∑ i, if differenceWord e t i = d then 1 else 0) +
    ((if (0 : Fin p) = d then 1 else 0) +
    (∑ i, if differenceWord f t i = d then 1 else 0)) = 2 * h at hh
  simp only [count_sum, eq_comm (a := (0 : Fin p))] at hh
  split <;> split at hh <;> omega

/-- A finite test for two exponent words in an alphabet of prime order. -/
@[expose]
def FlatCounts (e f : G → Fin p) (h : ℕ) : Prop :=
  (∀ d, digitCount e d + (if d = 0 then 1 else 0) = h) ∧
  (∀ d, digitCount f d + (if d = 0 then 1 else 0) = h) ∧
  ∀ t, t ≠ 1 → ∀ d, digitCount (differenceWord e t) d +
    digitCount (differenceWord f t) d + (if d = 0 then 2 else 0) = 2 * h

/-- The corrected row and lag histograms characterize a normalized pair
over a prime alphabet. -/
theorem normalized_iff_flat_counts (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p)
    (hc : Fintype.card G + 1 = h * p) (e f : G → Fin p) :
    (powerRow ζ e, powerRow ζ f) ∈ normalizedPairs p G ↔ FlatCounts e f h := by
  constructor
  · intro w
    exact ⟨completed_counts hp hζ hc e w.2.1, completed_counts hp hζ hc f w.2.2,
      fun t ht => lag_counts hp hζ hc e f t (w.1.2.2 t ht)⟩
  · rintro ⟨he, hf, hl⟩
    exact pair_of_digit_counts hζ hp.one_lt e f h he hf hl

end ConductorDescent
