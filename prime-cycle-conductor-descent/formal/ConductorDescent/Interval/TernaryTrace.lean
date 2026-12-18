module

public import ConductorDescent.Interval.TernaryTable
import ConductorDescent.Boundary.Roots

/-!
# The real trace of a ternary lag

A cube root and its conjugate add to two for the identity and minus one
otherwise. Applying this first to row sums and then to the pooled lag
equations gives the input to the finite test.
-/

public section

namespace ConductorDescent.Interval.Ternary

open Boundary

/-- Evaluate a ternary exponent word at a primitive cube root. -/
@[expose]
noncomputable def row (ω : ℂ) (W : Word) : CyclicTime 8 → ℂ :=
  fun x => ω ^ (W x.toAdd).val

variable {ω : ℂ}

/-- All ternary rows admit this description in exponents. -/
theorem row_of_letters (h : IsPrimitiveRoot ω 3) {A : CyclicTime 8 → ℂ} (ha : IsRow 3 A) :
    ∃ W : Word, row ω W = A := by
  have sites (x : Fin 8) : ∃ i : Fin 3, ω ^ i.val = A (Multiplicative.ofAdd x) := by
    obtain ⟨j, hj, eq⟩ := h.eq_pow_of_pow_eq_one (ha (Multiplicative.ofAdd x))
    exact ⟨⟨j, hj⟩, eq⟩
  choose W hW using sites
  exact ⟨W, funext fun x => hW x.toAdd⟩

private theorem cubic_trace {z : ℂ} (hz : z ∈ roots 3) (ne : z ≠ 1) : z + star z = -1 := by
  have nz := letter_ne_zero (by decide : 3 ≠ 0) hz
  have cube : z ^ 3 = 1 := hz
  have inv : star z = z ^ 2 := by
    rw [star_eq_inv (by decide : 3 ≠ 0) hz, ← one_div, div_eq_iff nz,
      ← pow_succ, cube]
  have van : (z - 1) * (z + z ^ 2 + 1) = 0 := by linear_combination cube
  rw [inv]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp van).resolve_left (sub_ne_zero.mpr ne))

private theorem trace_term (h : IsPrimitiveRoot ω 3) (i j : Fin 3) :
    let z := ω ^ i.val * star (ω ^ j.val)
    z + star z = 3 * ((if i = j then 1 else 0 : ℕ) : ℂ) - 1 := by
  intro z
  have hj : ω ^ j.val ∈ roots 3 := letter_pow h.pow_eq_one
  have eq : z = 1 ↔ i = j := by
    dsimp only [z]
    rw [star_eq_inv (by decide : 3 ≠ 0) hj, ← div_eq_mul_inv,
      div_eq_one_iff_eq (letter_ne_zero (by decide : 3 ≠ 0) hj)]
    exact ⟨fun e => Fin.ext (h.pow_inj i.isLt j.isLt e), fun e => by rw [e]⟩
  by_cases he : i = j
  · rw [eq.mpr he]
    norm_num [he]
  · have hz : z ∈ roots 3 := letter_product_star (letter_pow h.pow_eq_one) hj
    rw [cubic_trace hz (mt eq.mp he)]
    simp [he]

private theorem trace_sum (h : IsPrimitiveRoot ω 3) (W V : Word) :
    let s := ∑ x, ω ^ (W x).val * star (ω ^ (V x).val)
    s + star s = 3 * (↑(∑ x, if W x = V x then 1 else 0 : ℕ) : ℂ) - 8 := by
  dsimp only
  rw [star_sum, ← Finset.sum_add_distrib]
  simp only [trace_term h, Finset.sum_sub_distrib, ← Finset.mul_sum, Nat.cast_sum]
  simp

/-- A normalized ternary row has two zeros and three ones in exponents. -/
theorem counts (h : IsPrimitiveRoot ω 3) {W : Word} (s : rowSum (row ω W) = -1) :
    count W 0 = 2 ∧ count W 1 = 3 := by
  have sum : (∑ x, ω ^ (W x).val) = -1 :=
    ((Multiplicative.ofAdd : Fin 8 ≃ CyclicTime 8).sum_comp (row ω W)).trans s
  have trace (j : Fin 3) :
      -star (ω ^ j.val) + star (-star (ω ^ j.val)) = 3 * (count W j : ℂ) - 8 := by
    have eq := trace_sum h W (fun _ => j)
    dsimp only at eq
    rw [← Finset.sum_mul, sum, neg_one_mul] at eq
    exact eq
  have zero := trace 0
  have one := trace 1
  norm_num at zero one
  have rel := cubic_trace h.pow_eq_one (h.ne_one (by decide))
  rw [Complex.star_def] at rel
  constructor
  · apply Nat.cast_injective (R := ℂ)
    norm_num
    linear_combination -zero / 3
  · apply Nat.cast_injective (R := ℂ)
    norm_num
    linear_combination (-one - rel) / 3

/-- The lag trace is three times the number of coincidences minus the row length. -/
theorem trace_lag (h : IsPrimitiveRoot ω 3) (W : Word) (t : Fin 8) :
    let v := autocorrelation (row ω W) (Multiplicative.ofAdd t)
    v + star v = 3 * (same W t : ℂ) - 8 := by
  intro v
  have eq : (∑ x, ω ^ (W x).val * star (ω ^ (W (x + t)).val)) = v :=
    (Multiplicative.ofAdd : Fin 8 ≃ CyclicTime 8).sum_comp
      (fun x => row ω W x * star (row ω W (x * Multiplicative.ofAdd t)))
  rw [← eq]
  exact trace_sum h W (fun x => W (x + t))

private theorem same_total (h : IsPrimitiveRoot ω 3) {W V : Word}
    (lag : LagEquations (row ω W) (row ω V)) (t : Fin 8) (nt : t ≠ 0) :
    same W t + same V t = 4 := by
  have eq := lag (Multiplicative.ofAdd t) nt
  have both := congrArg star eq
  rw [star_add, star_neg, star_ofNat] at both
  have l := trace_lag h W t
  have r := trace_lag h V t
  dsimp only at l r
  apply Nat.cast_injective (R := ℂ)
  push_cast
  linear_combination (eq + both - l - r) / 3

/-- The three nonidentity right lags used in the table require complementary keys. -/
theorem key_total (h : IsPrimitiveRoot ω 3) {W V : Word}
    (lag : ∀ t : CyclicTime 8, t ≠ 1 →
      autocorrelation (row ω W) t + autocorrelation (row ω V) t = -2) :
    key W + key V = 444 := by
  have a := same_total h lag 1 (by decide)
  have b := same_total h lag 2 (by decide)
  have c := same_total h lag 3 (by decide)
  unfold key
  omega

end ConductorDescent.Interval.Ternary
