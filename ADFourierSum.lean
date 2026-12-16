module

public import ADResults

/-! # The Fourier sum without the extra bits (Section 8, proof of `thm:rate`)

Take `f = 1` in Lemma `lem:spec` and write `F(y) = E_{x∼P} y(x)` for the coefficients of the
sum law `P` of the input list. The counting estimate `sum_of_count` integrates the spectrum
count into `∑_y |F(y)|^t ≤ 2^{n - M_s + 8 C M_s 2^{-T/(2C)} + 3}` with `T = t/(q^C s)` and
`T ≥ 8 C`, where `n = log |G|`.

The three extra bits are removed by independent products, as in the manuscript. On `G^N`
with the list of product laws and the product pairing (`perfect.pi`), the coefficient of the
sum law at a tuple is the product of the coefficients at its coordinates (`sumMass_piLaw`),
so the Fourier sum on the product is the `N`-th power of the original sum. The log size
is `N n`, the minimum cost is `N M_s` (`isLeast_piLaw`) and `T` is unchanged. Taking `N`-th
roots and letting `N` grow (`le_of_forall_pow_le_mul_pow`) gives
`∑_y |F(y)|^t ≤ 2^{n - M_s + 8 C M_s 2^{-T/(2C)}}`.

The constants of the printed claim are `C₅ = C` (the exponent of Lemma `lem:spec`),
`C' = 8 C`, `c = 1/(2C)`, and "sufficiently large" means `T ≥ 8 C`. -/

public section
noncomputable section

namespace ApproximateDuality

open scoped BigOperators
open Classical

section Coefficients

variable {G D : Type} [Fintype G] {e : G → D → ℂ}

/-- **Product coefficients.** If a law on `G^N` has the product masses of a law `r` on `G`,
then its unweighted coefficient for the product pairing at a tuple is the product of the
coefficients of `r` at the coordinates. -/
theorem weightedCoeff_pi {N : ℕ} (P : Law (Fin N → G)) (r : Law G)
    (hP : ∀ x, P.mass x = ∏ j, r.mass (x j)) (y : Fin N → D) :
    weightedCoeff (fun (x : Fin N → G) (y : Fin N → D) => ∏ i, e (x i) (y i)) P
        (fun _ => 1) y =
      ∏ j, weightedCoeff e r (fun _ => 1) (y j) := by
  unfold weightedCoeff
  rw [Fintype.prod_sum (fun j x => (r.mass x : ℂ) * 1 * e x (y j))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hP x, Complex.ofReal_prod]
  simp only [mul_one, Finset.prod_mul_distrib]

/-- The coefficient of the sum of the product laws `X_i^{⊗N}` for the product pairing is the
product over coordinates of the coefficients of the sum law of the original list. -/
theorem weightedCoeff_sumLaw_piLaw [AddCommGroup G] {k : ℕ} (p : Fin k → Law G) (N : ℕ)
    (y : Fin N → D) :
    weightedCoeff (fun (x : Fin N → G) (y : Fin N → D) => ∏ i, e (x i) (y i))
        (sumLaw fun i => piLaw (p i) N) (fun _ => 1) y =
      ∏ j, weightedCoeff e (sumLaw p) (fun _ => 1) (y j) :=
  weightedCoeff_pi _ _ (fun x => by simp only [sumLaw_mass, sumMass_piLaw]) y

omit [Fintype G] in
/-- A sum over tuples of products of norms to a power is the power of the sum. -/
theorem sum_norm_prod_pow [Fintype D] (c : D → ℂ) (N t : ℕ) :
    ∑ y : Fin N → D, ‖∏ j, c (y j)‖ ^ t = (∑ y, ‖c y‖ ^ t) ^ N := by
  have h : (∑ y, ‖c y‖ ^ t) ^ N = ∏ _j : Fin N, ∑ y, ‖c y‖ ^ t := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [norm_prod, Finset.prod_pow]

/-- **The Fourier sum of a product.** For the list of product laws on `G^N` and the product
pairing, the `t`-th power sum of the coefficients of the sum law is the `N`-th power of the
original power sum. -/
theorem sum_coeff_pow_piLaw [AddCommGroup G] [Fintype D] {k : ℕ} (p : Fin k → Law G) (N t : ℕ) :
    ∑ y : Fin N → D,
        ‖weightedCoeff (fun (x : Fin N → G) (y : Fin N → D) => ∏ i, e (x i) (y i))
          (sumLaw fun i => piLaw (p i) N) (fun _ => 1) y‖ ^ t =
      (∑ y, ‖weightedCoeff e (sumLaw p) (fun _ => 1) y‖ ^ t) ^ N := by
  simp only [weightedCoeff_sumLaw_piLaw]
  exact sum_norm_prod_pow _ N t

end Coefficients

/-- **The Fourier sum with three extra bits.** The spectrum bound `spectrumAt C` and the
counting estimate give, for a lower bound `M ≥ 0` on the cost at `s` and `t ≥ 8 C q^C s`,
`∑_y |F(y)|^t ≤ 2^{n - M + 8 C M 2^{-t/(2 C q^C s)} + 3}` with `n = log |G|`. -/
theorem sum_coeff_pow_le_add_three {C : ℝ} (hC : 1 ≤ C) (hsp : spectrumAt C) {q : ℕ}
    (hq : 2 ≤ q) {F D : Type} [Fintype F] [Fintype D] [AddCommGroup F] [AddCommGroup D]
    (kill : ∀ x : F, q • x = 0) {e : F → D → ℂ} (he : perfect e) {k : ℕ} (hk : 1 ≤ k)
    (p : Fin k → Law F) {s M : ℝ} (hs : 1 ≤ s) (hM0 : 0 ≤ M) (hM : ∀ H, M ≤ costM p s H)
    {t : ℕ} (ht : 8 * C * ((q : ℝ) ^ C * s) ≤ t) :
    ∑ y, ‖weightedCoeff e (sumLaw p) (fun _ => 1) y‖ ^ t ≤
      (2 : ℝ) ^ (bits (Fintype.card F) - M +
        8 * C * M * (2 : ℝ) ^ (-(t : ℝ) / (2 * C * ((q : ℝ) ^ C * s))) + 3) := by
  have hq0 : (0 : ℝ) < q := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hQ : 0 < (q : ℝ) ^ C * s := mul_pos (Real.rpow_pos_of_pos hq0 C) (by linarith)
  exact sum_of_count (fun y => ‖weightedCoeff e (sumLaw p) (fun _ => 1) y‖)
    (fun y => norm_nonneg _) (norm_weightedCoeff_one_le he (sumLaw p))
    (bits (Fintype.card F) - M) M ((q : ℝ) ^ C * s) C t hM0 hQ hC ht
    fun u hu S hS => hsp q hq F D kill e he k hk p s M hs hM0 hM (fun _ => 1)
      (fun _ => by simp) u hu S hS

/-- **The Fourier sum without the extra bits.** For a lower bound `M ≥ 0` on the cost at
`s` and `t ≥ 8 C q^C s`, the spectrum bound `spectrumAt C` gives
`∑_y |F(y)|^t ≤ 2^{n - M + 8 C M 2^{-t/(2 C q^C s)}}` with `n = log |G|`. The three bits of
`sum_coeff_pow_le_add_three` are removed by applying it to independent products and taking
`N`-th roots. -/
theorem sum_coeff_pow_le_of_spectrum {C : ℝ} (hC : 1 ≤ C) (hsp : spectrumAt C) {q : ℕ}
    (hq : 2 ≤ q) {F D : Type} [Fintype F] [Fintype D] [AddCommGroup F] [AddCommGroup D]
    (kill : ∀ x : F, q • x = 0) {e : F → D → ℂ} (he : perfect e) {k : ℕ} (hk : 1 ≤ k)
    (p : Fin k → Law F) {s M : ℝ} (hs : 1 ≤ s) (hM0 : 0 ≤ M) (hM : ∀ H, M ≤ costM p s H)
    {t : ℕ} (ht : 8 * C * ((q : ℝ) ^ C * s) ≤ t) :
    ∑ y, ‖weightedCoeff e (sumLaw p) (fun _ => 1) y‖ ^ t ≤
      (2 : ℝ) ^ (bits (Fintype.card F) - M +
        8 * C * M * (2 : ℝ) ^ (-(t : ℝ) / (2 * C * ((q : ℝ) ^ C * s)))) := by
  obtain ⟨m, hmin⟩ := exists_isLeast_cost p s
  obtain ⟨B, hB⟩ := hmin.1
  have hMm : M ≤ m := le_of_le_of_eq (hM B) hB
  refine le_of_forall_pow_le_mul_pow (c := (2 : ℝ) ^ (3 : ℝ)) (Real.rpow_pos_of_pos two_pos _)
    fun N => ?_
  have killN : ∀ x : Fin N → F, q • x = 0 := fun x => funext fun i => by simp [kill]
  have hminN := isLeast_piLaw p (by linarith : (0 : ℝ) ≤ s) hmin N
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 := sum_coeff_pow_le_add_three hC hsp hq killN (he.pi N) hk
    (fun i => piLaw (p i) N) hs (mul_nonneg hN0 hM0)
    (fun H => (mul_le_mul_of_nonneg_left hMm hN0).trans (hminN.2 ⟨H, rfl⟩)) ht
  rw [sum_coeff_pow_piLaw, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, bits_pow] at h1
  refine h1.trans (le_of_eq ?_)
  rw [← Real.rpow_natCast ((2 : ℝ) ^ _) N, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
  congr 1
  ring

/-- **Integrating the spectrum estimate (`fourier-sum`).** There is an
absolute `C ≥ 1` for which the spectrum bound `spectrumAt C` of Lemma `lem:spec` holds and
the following is true. Let `q ≥ 2` kill `G`, let `e` be a perfect pairing of `G` with `D`,
let `X₁, …, X_k` be `k ≥ 1` laws on `G` with sum law `P`, let `s ≥ 1`, and let `M` be the
least cost `M_s`. Put `T = t/(q^C s)`. If `T ≥ 8 C`, then the coefficients
`F(y) = E_{x∼P} e(x, y)` satisfy `∑_y |F(y)|^t ≤ 2^{n - M_s + 8 C M_s 2^{-T/(2C)}}` with
`n = log |G|`. So `C₅ = C`, `C' = 8 C`, `c = 1/(2C)`, and there are no extra bits. -/
theorem fourier_sum :
    ∃ C : ℝ, 1 ≤ C ∧ spectrumAt C ∧
      ∀ q : ℕ, 2 ≤ q → ∀ (F D : Type) [Fintype F] [Fintype D] [AddCommGroup F]
        [AddCommGroup D], (∀ x : F, q • x = 0) → ∀ e : F → D → ℂ, perfect e →
      ∀ k : ℕ, 1 ≤ k → ∀ (p : Fin k → Law F) (s M : ℝ), 1 ≤ s →
      IsLeast (Set.range (costM p s)) M → ∀ t : ℕ,
        let T := (t : ℝ) / ((q : ℝ) ^ C * s)
        8 * C ≤ T →
        ∑ y, ‖weightedCoeff e (sumLaw p) (fun _ => 1) y‖ ^ t ≤
          (2 : ℝ) ^ (bits (Fintype.card F) - M + 8 * C * M * (2 : ℝ) ^ (-(T / (2 * C)))) := by
  obtain ⟨C, hC, hsp⟩ := spectrum_holds
  refine ⟨C, hC, hsp, ?_⟩
  intro q hq F D _ _ _ _ kill e he k hk p s M hs hM t
  dsimp only
  intro hT
  have hq0 : (0 : ℝ) < q := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hQ : 0 < (q : ℝ) ^ C * s := mul_pos (Real.rpow_pos_of_pos hq0 C) (by linarith)
  have ht : 8 * C * ((q : ℝ) ^ C * s) ≤ t := (le_div_iff₀ hQ).mp hT
  obtain ⟨B, hB⟩ := hM.1
  have hM0 : 0 ≤ M := by
    rw [← hB]
    exact add_nonneg (logSize_nonneg B)
      (mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => collision_nonneg (p i) B))
  have h := sum_coeff_pow_le_of_spectrum hC hsp hq kill he hk p hs hM0
    (fun H => hM.2 ⟨H, rfl⟩) ht
  refine h.trans (le_of_eq ?_)
  congr 3
  field_simp

end ApproximateDuality
