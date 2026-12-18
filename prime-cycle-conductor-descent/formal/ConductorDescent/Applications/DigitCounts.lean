module

public import ConductorDescent.Statements.Pairs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import ConductorDescent.Applications.VanishingDigits

/-!
# Checking a pair from its digit counts

A row is written as powers of a fixed primitive root. Equal counts after the
corrections give sum negative one for each row and pooled correlation negative
two at every required lag.
-/

public section

namespace ConductorDescent

variable {G : Type*} {m : ℕ}

/-- The number of sites bearing one digit. -/
@[expose]
def digitCount [Fintype G] (e : G → Fin m) (d : Fin m) : ℕ :=
  (Finset.univ.filter fun x => e x = d).card

/-- The exponent of a product at right lag, reduced modulo the alphabet order. -/
@[expose]
def differenceWord [Group G] (e : G → Fin m) (t x : G) : Fin m :=
  e x - e (x * t)

/-- The complex row obtained by replacing each digit by a power of the root. -/
@[expose]
noncomputable def powerRow (ζ : ℂ) (e : G → Fin m) : G → ℂ :=
  fun x => ζ ^ (e x).val

/-- A word of exponents over a primitive root takes values in its alphabet. -/
theorem power_row_alphabet {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (e : G → Fin m) :
    IsRow m (powerRow ζ e) := by
  intro i
  change (ζ ^ (e i).val) ^ m = 1
  rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

variable [Fintype G]

private theorem sum_by_digit (ζ : ℂ) (e : G → Fin m) :
    rowSum (powerRow ζ e) = ∑ d, (digitCount e d : ℂ) * ζ ^ d.val := by
  rw [rowSum, ← Finset.sum_fiberwise _ e]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [digitCount, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl (fun x hx => by rw [powerRow, (Finset.mem_filter.mp hx).2])

private theorem corrected_sum [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hm : 1 < m)
    (c : Fin m → ℕ) (k h : ℕ) (hc : ∀ d, c d + (if d = 0 then k else 0) = h) :
    ∑ d, (c d : ℂ) * ζ ^ d.val = -(k : ℂ) := by
  have hz : ∑ d : Fin m, ζ ^ d.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun d => ζ ^ d), hζ.geom_sum_eq_zero hm]
  have hs : ∑ d : Fin m, ((c d + (if d = 0 then k else 0) : ℕ) : ℂ) * ζ ^ d.val = 0 := by
    simp_rw [hc]
    rw [← Finset.mul_sum, hz, mul_zero]
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_zero, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Fintype.sum_ite_eq', Fin.val_zero, pow_zero, mul_one] at hs
  exact eq_neg_of_add_eq_zero_left hs

/-- At a right lag the complex product is the power indexed by the directed
difference of the two digits. -/
theorem power_row_lag [Group G] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (e : G → Fin m) (t : G) :
    autocorrelation (powerRow ζ e) t = rowSum (powerRow ζ (differenceWord e t)) := by
  exact Finset.sum_congr rfl fun x _ => by
    rw [powerRow, powerRow, powerRow, differenceWord, Fin.val_sub,
      ← pow_eq_pow_mod _ hζ.pow_eq_one,
      show m - (e (x * t)).val + (e x).val = (e x).val + m - (e (x * t)).val by omega,
      power_difference hζ]

/-- A direct test of all row and lag histograms suffices for a normalized pair. -/
theorem pair_of_digit_counts [Group G] [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (hm : 1 < m) (e f : G → Fin m) (h : ℕ)
    (he : ∀ d, digitCount e d + (if d = 0 then 1 else 0) = h)
    (hf : ∀ d, digitCount f d + (if d = 0 then 1 else 0) = h)
    (hc : ∀ t, t ≠ 1 → ∀ d, digitCount (differenceWord e t) d +
      digitCount (differenceWord f t) d + (if d = 0 then 2 else 0) = 2 * h) :
    (powerRow ζ e, powerRow ζ f) ∈ normalizedPairs m G := by
  refine ⟨⟨power_row_alphabet hζ e, power_row_alphabet hζ f, ?_⟩, ?_, ?_⟩
  · intro t ht
    rw [power_row_lag hζ, power_row_lag hζ, sum_by_digit, sum_by_digit,
      ← Finset.sum_add_distrib]
    have hz := corrected_sum hζ hm (fun d => digitCount (differenceWord e t) d +
      digitCount (differenceWord f t) d) 2 (2 * h) (hc t ht)
    simpa only [Nat.cast_add, add_mul, Nat.cast_ofNat] using hz
  · rw [sum_by_digit]
    simpa only [Nat.cast_one] using corrected_sum hζ hm (digitCount e) 1 h he
  · rw [sum_by_digit]
    simpa only [Nat.cast_one] using corrected_sum hζ hm (digitCount f) 1 h hf

end ConductorDescent
