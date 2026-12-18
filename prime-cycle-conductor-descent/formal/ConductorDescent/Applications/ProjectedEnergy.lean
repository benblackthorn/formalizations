module

public import ConductorDescent.Boundary.Shortage
public import ConductorDescent.Statements.Cycles

/-!
# A bound on the principal sums after taking powers

The projected corrected sums need not vanish. Their real parts, accumulated
over all nonidentity lags, give the excess over the ordinary pooled
energy of two.
-/

public section

namespace ConductorDescent

open Boundary

variable {G : Type*} [Group G] [Fintype G]
  {k : ℕ} {A B : G → ℂ}

private theorem autocorrelation_total (W : G → ℂ) :
    (∑ t, autocorrelation W t) = ((‖rowSum W‖ ^ 2 : ℝ) : ℂ) := by
  have hs : ∑ t, autocorrelation W t = rowSum W * star (rowSum W) := by
    unfold autocorrelation rowSum
    rw [Finset.sum_comm, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    exact congrArg (W x * ·) (Equiv.sum_comp (Equiv.mulLeft x) (fun y => star (W y)))
  rw [hs, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem autocorrelation_diagonal (hk : 0 < k) (h : IsRow k A) :
    autocorrelation A 1 = Fintype.card G := by
  have he (x : G) : A x * star (A x) = 1 := by
    rw [star_eq_inv hk.ne' (h x), mul_inv_cancel₀ (letter_ne_zero hk.ne' (h x))]
  simp only [autocorrelation, mul_one, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Relate the sum on a powered list to the autocorrelations of the powered rows. -/
theorem powered_lag (A B : G → ℂ) (q : ℕ) (t : G) :
    ((rowBag (correctedList A B t)).map (· ^ q)).sum =
      autocorrelation (fun i => A i ^ q) t + autocorrelation (fun i => B i ^ q) t + 2 := by
  unfold rowBag
  rw [Multiset.map_map]
  change (∑ i, correctedList A B t i ^ q) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_option]
  change 1 ^ q + (∑ x, (A x * star (A (x * t))) ^ q) +
    (1 ^ q + (∑ x, (B x * star (B (x * t))) ^ q)) = _
  simp only [autocorrelation, mul_pow, star_pow, one_pow]
  rw [add_add_add_comm, one_add_one_eq_two, add_comm]

/-- The excess over two is precisely the sum of the projected corrected
sums at the nonidentity lags. -/
theorem projected_identity [DecidableEq G] (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (q : ℕ) :
    (∑ t ∈ Finset.univ.erase 1, ((rowBag (correctedList A B t)).map (· ^ q)).sum) =
      ((‖rowSum (fun x => A x ^ q)‖ ^ 2 + ‖rowSum (fun x => B x ^ q)‖ ^ 2 - 2 : ℝ) : ℂ) := by
  let U := fun x => A x ^ q
  let V := fun x => B x ^ q
  let f (t : G) := autocorrelation U t + autocorrelation V t + 2
  have hs : ∑ t, f t = ((‖rowSum U‖ ^ 2 + ‖rowSum V‖ ^ 2 : ℝ) : ℂ) + Fintype.card G * 2 := by
    unfold f
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, autocorrelation_total,
      autocorrelation_total, Complex.ofReal_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h₁ : f 1 = 2 * Fintype.card G + 2 := by
    have hu : IsRow k U := fun i => letter_pow (hA i)
    have hv : IsRow k V := fun i => letter_pow (hB i)
    unfold f
    rw [autocorrelation_diagonal hk hu, autocorrelation_diagonal hk hv, two_mul]
  simp_rw [powered_lag]
  change (∑ t ∈ Finset.univ.erase 1, f t) = ((‖rowSum U‖ ^ 2 + ‖rowSum V‖ ^ 2 - 2 : ℝ) : ℂ)
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ 1), h₁] at hs
  rw [eq_sub_of_add_eq hs, Complex.ofReal_sub, Complex.ofReal_ofNat]
  ring

/-- A uniform bound on the projected corrected sums gives an upper bound
for the squared norms of the two projected row sums. -/
theorem projected_energy (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (q : ℕ) {b : ℝ}
    (hb : ∀ t : G, t ≠ 1 → ‖((rowBag (correctedList A B t)).map (· ^ q)).sum‖ ≤ b) :
    ‖rowSum (fun x => A x ^ q)‖ ^ 2 + ‖rowSum (fun x => B x ^ q)‖ ^ 2 ≤
      2 + (Fintype.card G - 1 : ℕ) * b := by
  classical
  have hl := Finset.sum_le_card_nsmul (Finset.univ.erase 1)
    (fun t => ((rowBag (correctedList A B t)).map (· ^ q)).sum.re) b
    (fun t ht => (Complex.re_le_norm _).trans (hb t (Finset.mem_erase.mp ht).1))
  rw [← Complex.re_sum, projected_identity hk hA hB q, Complex.ofReal_re,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul] at hl
  linarith

end ConductorDescent
