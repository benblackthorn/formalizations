module

public import ADSigns
public import ADMixLower

/-!
# Character pairings and even moments

Orthogonality, equality of orders, the norm of the character table and
the collision entropy bound in Section 5 for a perfect pairing.
-/

public section
noncomputable section

namespace ApproximateDuality

open scoped BigOperators ComplexConjugate
open Classical

variable {G D : Type} [AddCommGroup G] [AddCommGroup D]

/-! ### Algebra of a perfect pairing -/

section Algebra

variable {e : G → D → ℂ}

/-- Swapping the arguments of a perfect pairing gives a perfect pairing. -/
theorem perfect.swap (he : perfect e) : perfect (fun y x => e x y) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := he
  exact ⟨fun y x => h1 x y, fun y y' x => h3 x y y', fun y x x' => h2 x x' y,
    fun y hy => h5 y hy, fun x hx => h4 x hx⟩

/-- Every value of a perfect pairing has modulus one. -/
theorem perfect.norm_eq (he : perfect e) (x : G) (y : D) : ‖e x y‖ = 1 := he.1 x y

/-- Every value of a perfect pairing is nonzero. -/
theorem perfect.ne_zero (he : perfect e) (x : G) (y : D) : e x y ≠ 0 := by
  intro h
  have h1 := he.norm_eq x y
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

/-- Additivity in the first argument. -/
theorem perfect.add_left (he : perfect e) (x x' : G) (y : D) :
    e (x + x') y = e x y * e x' y := he.2.1 x x' y

/-- Additivity in the second argument. -/
theorem perfect.add_right (he : perfect e) (x : G) (y y' : D) :
    e x (y + y') = e x y * e x y' := he.2.2.1 x y y'

/-- The pairing is one at the zero of the first group. -/
theorem perfect.zero_left (he : perfect e) (y : D) : e 0 y = 1 := by
  have h := he.add_left 0 0 y
  rw [add_zero] at h
  exact mul_left_cancel₀ (he.ne_zero 0 y) (h.symm.trans (mul_one _).symm)

/-- The pairing is one at the zero of the second group. -/
theorem perfect.zero_right (he : perfect e) (x : G) : e x 0 = 1 := he.swap.zero_left x

/-- A value times its conjugate is one. -/
theorem perfect.mul_conj (he : perfect e) (x : G) (y : D) : e x y * conj (e x y) = 1 := by
  rw [Complex.mul_conj', he.norm_eq]
  simp

/-- Negation in the first argument conjugates. -/
theorem perfect.neg_left (he : perfect e) (x : G) (y : D) : e (-x) y = conj (e x y) := by
  have h1 : e x y * e (-x) y = 1 := by rw [← he.add_left, add_neg_cancel, he.zero_left]
  exact mul_left_cancel₀ (he.ne_zero x y) (h1.trans (he.mul_conj x y).symm)

/-- Subtraction in the first argument. -/
theorem perfect.sub_left (he : perfect e) (x x' : G) (y : D) :
    e (x - x') y = e x y * conj (e x' y) := by
  rw [sub_eq_add_neg, he.add_left, he.neg_left]

/-- A finite sum in the first argument becomes a product. -/
theorem perfect.sum_left {ι : Type} (he : perfect e) (s : Finset ι) (f : ι → G) (y : D) :
    e (∑ i ∈ s, f i) y = ∏ i ∈ s, e (f i) y := by
  induction s using Finset.induction_on with
  | empty => simp [he.zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, he.add_left, ih]

/-- Multiples in the first argument become powers. -/
theorem perfect.nsmul_left (he : perfect e) (n : ℕ) (x : G) (y : D) :
    e (n • x) y = e x y ^ n := by
  induction n with
  | zero => simp [he.zero_left]
  | succ n ih => rw [succ_nsmul, he.add_left, ih, pow_succ]

/-- Multiples in the second argument become powers. -/
theorem perfect.nsmul_right (he : perfect e) (n : ℕ) (x : G) (y : D) :
    e x (n • y) = e x y ^ n :=
  he.swap.nsmul_left n y x

/-- If `q` kills the first group, every value is a `q`-th root of unity. -/
theorem perfect.pow_eq_one (he : perfect e) {q : ℕ} (hq : ∀ x : G, q • x = 0) (x : G) (y : D) :
    e x y ^ q = 1 := by
  rw [← he.nsmul_left, hq, he.zero_left]

/-- If `q` kills the first group of a perfect pairing, it kills the second. -/
theorem perfect.nsmul_eq_zero (he : perfect e) {q : ℕ} (hq : ∀ x : G, q • x = 0) (y : D) :
    q • y = 0 :=
  he.2.2.2.2 (q • y) fun x => by rw [he.nsmul_right, he.pow_eq_one hq]

end Algebra

/-! ### Orthogonality, orders and the operator norm -/

section Orthogonality

variable [Fintype G] [Fintype D] {e : G → D → ℂ}

omit [Fintype G] in
/-- Orthogonality: summing a nontrivial character over the second group gives zero. -/
theorem perfect.sum_right (he : perfect e) (x : G) :
    ∑ y, e x y = if x = 0 then (Fintype.card D : ℂ) else 0 := by
  split_ifs with hx
  · subst hx
    simp [he.zero_left]
  · obtain ⟨y0, hy0⟩ : ∃ y0, e x y0 ≠ 1 := by
      by_contra h
      exact hx (he.2.2.2.1 x fun y => Classical.byContradiction fun hy => h ⟨y, hy⟩)
    have hS : (∑ y, e x y) * e x y0 = ∑ y, e x y := by
      rw [Finset.sum_mul]
      exact Fintype.sum_equiv (Equiv.addRight y0) _ _ (fun y => by simp [he.add_right])
    by_contra hS0
    exact hy0 (mul_left_cancel₀ hS0 (hS.trans (mul_one _).symm))

omit [Fintype D] in
/-- Orthogonality: summing a nontrivial character over the first group gives zero. -/
theorem perfect.sum_left_eq (he : perfect e) (y : D) :
    ∑ x, e x y = if y = 0 then (Fintype.card G : ℂ) else 0 :=
  he.swap.sum_right y

/-- The two groups of a perfect pairing have the same order. -/
theorem perfect.card_eq (he : perfect e) : Fintype.card G = Fintype.card D := by
  have h1 : ∑ x, ∑ y, e x y = (Fintype.card D : ℂ) := by simp [he.sum_right]
  have h2 : ∑ x, ∑ y, e x y = (Fintype.card G : ℂ) := by
    rw [Finset.sum_comm]
    simp [he.sum_left_eq]
  exact_mod_cast h2.symm.trans h1

/-- Parseval's identity for the character table. -/
theorem perfect.sum_norm_sq (he : perfect e) (a : G → ℂ) :
    ∑ y, ‖∑ x, a x * e x y‖ ^ 2 = Fintype.card D * ∑ x, ‖a x‖ ^ 2 := by
  have key : ∀ y, ((‖∑ x, a x * e x y‖ ^ 2 : ℝ) : ℂ) =
      ∑ x, ∑ x', a x * conj (a x') * e (x - x') y := by
    intro y
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
    rw [map_mul, he.sub_left]
    ring
  have hC : ((∑ y, ‖∑ x, a x * e x y‖ ^ 2 : ℝ) : ℂ) =
      ((Fintype.card D * ∑ x, ‖a x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    calc ∑ y, ((‖∑ x, a x * e x y‖ ^ 2 : ℝ) : ℂ)
        = ∑ y, ∑ x, ∑ x', a x * conj (a x') * e (x - x') y :=
          Finset.sum_congr rfl (fun y _ => key y)
      _ = ∑ x, ∑ x', a x * conj (a x') * ∑ y, e (x - x') y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x' _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ x, a x * conj (a x) * (Fintype.card D : ℂ) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          simp only [he.sum_right, sub_eq_zero, mul_ite, mul_zero]
          rw [Finset.sum_ite_eq]
          simp
      _ = _ := by
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Complex.mul_conj']
          ring
  exact_mod_cast hC

/-- The character table has operator norm at most the square root of the order. -/
theorem perfect.norm_sum_mul_le (he : perfect e) (a : G → ℂ) (b : D → ℂ) :
    ‖∑ x, ∑ y, a x * b y * e x y‖ ≤
      √(Fintype.card D) * √(∑ x, ‖a x‖ ^ 2) * √(∑ y, ‖b y‖ ^ 2) := by
  have h1 : ∑ x, ∑ y, a x * b y * e x y = ∑ y, b y * ∑ x, a x * e x y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [h1]
  calc ‖∑ y, b y * ∑ x, a x * e x y‖ ≤ ∑ y, ‖b y‖ * ‖∑ x, a x * e x y‖ :=
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun y _ => norm_mul _ _)))
    _ ≤ √(∑ y, ‖b y‖ ^ 2) * √(∑ y, ‖∑ x, a x * e x y‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
        rw [he.sum_norm_sq, Real.sqrt_mul (Nat.cast_nonneg _)]
        ring

end Orthogonality

/-! ### Jensen's inequality for powers -/

/-- Chebyshev's sum inequality for similarly ordered sequences with nonnegative weights. -/
theorem sum_mul_sum_le_sum_mul {ι : Type} [Fintype ι] (w a b : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hab : ∀ i j, 0 ≤ (a i - a j) * (b i - b j)) :
    (∑ i, w i * a i) * (∑ i, w i * b i) ≤ (∑ i, w i) * ∑ i, w i * (a i * b i) := by
  have h0 : 0 ≤ ∑ i, ∑ j, w i * w j * ((a i - a j) * (b i - b j)) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
      (fun j _ => mul_nonneg (mul_nonneg (hw i) (hw j)) (hab i j)))
  have h1 : ∑ i, ∑ j, w i * w j * ((a i - a j) * (b i - b j)) =
      2 * ((∑ i, w i) * ∑ i, w i * (a i * b i)) -
        2 * ((∑ i, w i * a i) * (∑ i, w i * b i)) := by
    have e1 : ∀ i j, w i * w j * ((a i - a j) * (b i - b j)) =
        w i * (a i * b i) * w j + w i * (w j * (a j * b j)) - w i * a i * (w j * b j) -
          w i * b i * (w j * a j) := by
      intros
      ring
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

/-- Jensen's inequality for a natural power of a nonnegative variable. -/
theorem pow_sum_le_sum_pow {ι : Type} [Fintype ι] (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hz : ∀ i, 0 ≤ z i) (n : ℕ) :
    (∑ i, w i * z i) ^ n ≤ ∑ i, w i * z i ^ n := by
  induction n with
  | zero => simp [hw1]
  | succ n ih =>
    have hs : 0 ≤ ∑ i, w i * z i := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hz i))
    calc (∑ i, w i * z i) ^ (n + 1) = (∑ i, w i * z i) ^ n * ∑ i, w i * z i := pow_succ _ _
      _ ≤ (∑ i, w i * z i ^ n) * ∑ i, w i * z i := mul_le_mul_of_nonneg_right ih hs
      _ ≤ (∑ i, w i) * ∑ i, w i * (z i ^ n * z i) :=
          sum_mul_sum_le_sum_mul w (fun i => z i ^ n) z hw (fun i j => by
            rcases le_total (z i) (z j) with h | h
            · exact mul_nonneg_of_nonpos_of_nonpos
                (sub_nonpos.2 (pow_le_pow_left₀ (hz i) h n)) (sub_nonpos.2 h)
            · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (hz j) h n)) (sub_nonneg.2 h))
      _ = ∑ i, w i * z i ^ (n + 1) := by simp [hw1, pow_succ]

/-! ### Pushforward weights -/

/-- Integrating a function against a pushforward weight. -/
theorem sum_fiber_mul {ι Z R : Type} [Fintype ι] [Fintype Z] [CommSemiring R] (f : ι → Z)
    (w : ι → R) (F : Z → R) :
    ∑ z, (∑ a, if f a = z then w a else 0) * F z = ∑ a, w a * F (f a) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- A pushforward weight has the same total. -/
theorem sum_fiber {ι Z R : Type} [Fintype ι] [Fintype Z] [AddCommMonoid R] (f : ι → Z)
    (w : ι → R) : ∑ z, (∑ a, if f a = z then w a else 0) = ∑ a, w a := by
  rw [Finset.sum_comm]
  simp

/-! ### Signed sums of independent draws -/

section Signed

/-- Signed sum of a tuple. Entries marked `true` are negated. -/
def signedSum {t : ℕ} (s : Fin t → Bool) (xs : Fin t → G) : G :=
  ∑ i, if s i then -xs i else xs i

/-- Product of the weights of a tuple, conjugating at the entries marked `true`. -/
def signedCoeff {t : ℕ} (a : G → ℂ) (s : Fin t → Bool) (xs : Fin t → G) : ℂ :=
  ∏ i, if s i then conj (a (xs i)) else a (xs i)

/-- Sign vector on `Fin (k + k)` marking the last `k` entries. -/
def halfSigns (k : ℕ) : Fin (k + k) → Bool := fun i => decide (k ≤ i.val)

variable [Fintype G]

/-- Probability that `t` independent draws from `p`, with the entries marked `true` negated,
sum to `z`. -/
def signedMass (p : Law G) {t : ℕ} (s : Fin t → Bool) (z : G) : ℝ :=
  ∑ xs : Fin t → G, if signedSum s xs = z then ∏ i, p.mass (xs i) else 0

omit [AddCommGroup G] in
/-- The product weights of `t` independent draws sum to one. -/
theorem Law.sum_prod_mass (p : Law G) (t : ℕ) : ∑ xs : Fin t → G, ∏ i, p.mass (xs i) = 1 := by
  calc ∑ xs : Fin t → G, ∏ i, p.mass (xs i) = ∏ _i : Fin t, ∑ x, p.mass x :=
        (Fintype.prod_sum (fun _ x => p.mass x)).symm
    _ = 1 := by simp [p.total]

/-- Signed sum laws are nonnegative. -/
theorem signedMass_nonneg (p : Law G) {t : ℕ} (s : Fin t → Bool) (z : G) :
    0 ≤ signedMass p s z :=
  Finset.sum_nonneg fun xs _ => by
    split_ifs
    · exact Finset.prod_nonneg fun i _ => p.nonneg _
    · exact le_rfl

/-- Signed sum laws have total mass one. -/
theorem sum_signedMass (p : Law G) {t : ℕ} (s : Fin t → Bool) : ∑ z, signedMass p s z = 1 := by
  unfold signedMass
  rw [sum_fiber, p.sum_prod_mass]

/-- Integrating a complex function against a signed sum law. -/
theorem sum_signedMass_mul (p : Law G) {t : ℕ} (s : Fin t → Bool) (F : G → ℂ) :
    ∑ z, (signedMass p s z : ℂ) * F z =
      ∑ xs : Fin t → G, (∏ i, (p.mass (xs i) : ℂ)) * F (signedSum s xs) := by
  unfold signedMass
  simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_prod,
    Complex.ofReal_zero]
  exact sum_fiber_mul _ _ _

/-- Signs do not change the collision probability of a sum of independent draws. In a
collision of two such sums, swap the two draws at every negative position. -/
theorem sum_signedMass_sq (p : Law G) {t : ℕ} (s : Fin t → Bool) :
    ∑ z, signedMass p s z ^ 2 = ∑ z, sumMass (fun _ : Fin t => p) z ^ 2 := by
  exact signed_collision (fun _ => p) s

/-- The product over `Fin (k + k)` of a number, conjugated on the last `k` factors, is the
`2k`-th power of its modulus. -/
theorem prod_halfSigns (k : ℕ) (z : ℂ) :
    ∏ i, (if halfSigns k i then conj z else z) = ((‖z‖ ^ (k + k) : ℝ) : ℂ) := by
  rw [Fin.prod_univ_add]
  have h1 : ∀ i : Fin k, halfSigns k (Fin.castAdd k i) = false := fun i => by
    simp [halfSigns, i.isLt]
  have h2 : ∀ i : Fin k, halfSigns k (Fin.natAdd k i) = true := fun i => by
    simp [halfSigns]
  simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true, Fin.prod_const]
  rw [← mul_pow, Complex.mul_conj', Complex.ofReal_pow, ← pow_mul, two_mul]

omit [AddCommGroup G] in
/-- The weights of a signed tuple are bounded by the product of probabilities. -/
theorem norm_signedCoeff_le {a : G → ℂ} {p : Law G} (ha : ∀ x, ‖a x‖ ≤ p.mass x) {t : ℕ}
    (s : Fin t → Bool) (xs : Fin t → G) : ‖signedCoeff a s xs‖ ≤ ∏ i, p.mass (xs i) := by
  unfold signedCoeff
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
  split_ifs
  · rw [Complex.norm_conj]
    exact ha _
  · exact ha _

end Signed

/-! ### Even moments -/

section Moments

variable [Fintype G] [Fintype D] {e : G → D → ℂ}

omit [Fintype G] [Fintype D] in
/-- Expansion of a product of a Fourier sum and its conjugates over tuples. -/
theorem perfect.prod_signed [Fintype G] (he : perfect e) (a : G → ℂ) {t : ℕ}
    (s : Fin t → Bool) (y : D) :
    ∏ i, (if s i then conj (∑ x, a x * e x y) else ∑ x, a x * e x y) =
      ∑ xs : Fin t → G, signedCoeff a s xs * e (signedSum s xs) y := by
  have h1 : ∀ i, (if s i then conj (∑ x, a x * e x y) else ∑ x, a x * e x y) =
      ∑ x, (if s i then conj (a x) else a x) * e (if s i then -x else x) y := by
    intro i
    cases h : s i
    · simp
    · simp [map_sum, he.neg_left]
  rw [Finset.prod_congr rfl (fun i _ => h1 i), Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun xs _ => ?_)
  rw [Finset.prod_mul_distrib, signedCoeff, signedSum, he.sum_left]

/-- The first even moment: expand the `2k`-th power over the first side, sum over the second
side and then take absolute values. -/
theorem perfect.sum_mass_norm_pow_le (he : perfect e) (p : Law G) (r : Law D) (a : G → ℂ)
    (ha : ∀ x, ‖a x‖ ≤ p.mass x) (k : ℕ) :
    ∑ y, r.mass y * ‖∑ x, a x * e x y‖ ^ (k + k) ≤
      ∑ z, signedMass p (halfSigns k) z * ‖∑ y, (r.mass y : ℂ) * e z y‖ := by
  have hexp : ∀ y, ((‖∑ x, a x * e x y‖ ^ (k + k) : ℝ) : ℂ) =
      ∑ xs, signedCoeff a (halfSigns k) xs * e (signedSum (halfSigns k) xs) y := by
    intro y
    rw [← prod_halfSigns, he.prod_signed]
  have hC : ((∑ y, r.mass y * ‖∑ x, a x * e x y‖ ^ (k + k) : ℝ) : ℂ) =
      ∑ xs, signedCoeff a (halfSigns k) xs *
        ∑ y, (r.mass y : ℂ) * e (signedSum (halfSigns k) xs) y := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun xs _ => Finset.sum_congr rfl (fun y _ => by ring))
  have hnn : 0 ≤ ∑ y, r.mass y * ‖∑ x, a x * e x y‖ ^ (k + k) :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (r.nonneg y) (pow_nonneg (norm_nonneg _) _))
  calc ∑ y, r.mass y * ‖∑ x, a x * e x y‖ ^ (k + k)
      = ‖((∑ y, r.mass y * ‖∑ x, a x * e x y‖ ^ (k + k) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    _ = ‖∑ xs, signedCoeff a (halfSigns k) xs *
          ∑ y, (r.mass y : ℂ) * e (signedSum (halfSigns k) xs) y‖ := by rw [hC]
    _ ≤ ∑ xs, ‖signedCoeff a (halfSigns k) xs‖ *
          ‖∑ y, (r.mass y : ℂ) * e (signedSum (halfSigns k) xs) y‖ :=
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun _ _ => norm_mul _ _)))
    _ ≤ ∑ xs, (∏ i, p.mass (xs i)) *
          ‖∑ y, (r.mass y : ℂ) * e (signedSum (halfSigns k) xs) y‖ :=
        Finset.sum_le_sum (fun xs _ => mul_le_mul_of_nonneg_right
          (norm_signedCoeff_le ha _ xs) (norm_nonneg _))
    _ = ∑ z, signedMass p (halfSigns k) z * ‖∑ y, (r.mass y : ℂ) * e z y‖ := by
        unfold signedMass
        rw [sum_fiber_mul]

omit [Fintype G] in
/-- The second even moment is exact: the `2m`-th power of the modulus of the averaged
character is the expectation of the pairing against the signed sum law. -/
theorem perfect.norm_pow_eq_sum (he : perfect e) (r : Law D) (m : ℕ) (z : G) :
    ((‖∑ y, (r.mass y : ℂ) * e z y‖ ^ (m + m) : ℝ) : ℂ) =
      ∑ w, (signedMass r (halfSigns m) w : ℂ) * e z w := by
  have h := he.swap.prod_signed (fun y => (r.mass y : ℂ)) (halfSigns m) z
  beta_reduce at h
  rw [← prod_halfSigns, h, sum_signedMass_mul]
  refine Finset.sum_congr rfl (fun ys _ => ?_)
  simp [signedCoeff, Complex.conj_ofReal]

/-- The expectation of the pairing on the two signed sum laws is real and nonnegative. -/
theorem perfect.sum_signedMass_mul_norm_pow (he : perfect e) (p : Law G) (r : Law D)
    (k m : ℕ) :
    ∑ z, signedMass p (halfSigns k) z * ‖∑ y, (r.mass y : ℂ) * e z y‖ ^ (m + m) =
      ‖∑ z, ∑ w, (signedMass p (halfSigns k) z : ℂ) * signedMass r (halfSigns m) w * e z w‖ := by
  have hnn : 0 ≤ ∑ z, signedMass p (halfSigns k) z * ‖∑ y, (r.mass y : ℂ) * e z y‖ ^ (m + m) :=
    Finset.sum_nonneg (fun z _ =>
      mul_nonneg (signedMass_nonneg _ _ _) (pow_nonneg (norm_nonneg _) _))
  have hC : ((∑ z, signedMass p (halfSigns k) z *
      ‖∑ y, (r.mass y : ℂ) * e z y‖ ^ (m + m) : ℝ) : ℂ) =
      ∑ z, ∑ w, (signedMass p (halfSigns k) z : ℂ) * signedMass r (halfSigns m) w * e z w := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Complex.ofReal_mul, he.norm_pow_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun w _ => by ring)
  rw [← hC, Complex.norm_real, Real.norm_of_nonneg hnn]

/-- The operator norm bound with real weights. -/
theorem perfect.norm_sum_real_mul_le (he : perfect e) (a : G → ℝ) (b : D → ℝ) :
    ‖∑ x, ∑ y, (a x : ℂ) * b y * e x y‖ ≤
      √(Fintype.card D) * √(∑ x, a x ^ 2) * √(∑ y, b y ^ 2) := by
  have h := he.norm_sum_mul_le (fun x => (a x : ℂ)) (fun y => (b y : ℂ))
  simpa [Complex.norm_real, sq_abs] using h

/-- The first inequality of (5.1): the weighted bias to the power `(k + k) * (m + m)` is at
most the expectation of the pairing at the two signed sums `A` and `B`. -/
theorem perfect.bias_pow_le_signed (he : perfect e) (p : Law G) (r : Law D) (f : G → ℂ)
    (g : D → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (k m : ℕ) :
    ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ ^ ((k + k) * (m + m)) ≤
      ‖∑ z, ∑ w, (signedMass p (halfSigns k) z : ℂ) * signedMass r (halfSigns m) w * e z w‖ := by
  set β := ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ with hβ
  have ha : ∀ x, ‖(p.mass x : ℂ) * f x‖ ≤ p.mass x := fun x => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg x)]
    exact mul_le_of_le_one_right (p.nonneg x) (hf x)
  have h1 : β ≤ ∑ y, r.mass y * ‖∑ x, (p.mass x : ℂ) * f x * e x y‖ := by
    have hsum : ∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y =
        ∑ y, ((r.mass y : ℂ) * g y) * ∑ x, (p.mass x : ℂ) * f x * e x y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [hβ, hsum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun y _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (r.nonneg y)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (r.nonneg y) (hg y))
      (norm_nonneg _)
  have h2 : (∑ y, r.mass y * ‖∑ x, (p.mass x : ℂ) * f x * e x y‖) ^ (k + k) ≤
      ∑ y, r.mass y * ‖∑ x, (p.mass x : ℂ) * f x * e x y‖ ^ (k + k) :=
    pow_sum_le_sum_pow _ _ r.nonneg r.total (fun _ => norm_nonneg _) _
  have h3 := he.sum_mass_norm_pow_le p r (fun x => (p.mass x : ℂ) * f x) ha k
  have h4 : (∑ z, signedMass p (halfSigns k) z * ‖∑ y, (r.mass y : ℂ) * e z y‖) ^ (m + m) ≤
      ∑ z, signedMass p (halfSigns k) z * ‖∑ y, (r.mass y : ℂ) * e z y‖ ^ (m + m) :=
    pow_sum_le_sum_pow _ _ (signedMass_nonneg p _) (sum_signedMass p _)
      (fun _ => norm_nonneg _) _
  have hβ0 : 0 ≤ β := norm_nonneg _
  calc β ^ ((k + k) * (m + m)) = (β ^ (k + k)) ^ (m + m) := pow_mul _ _ _
    _ ≤ ((∑ y, r.mass y * ‖∑ x, (p.mass x : ℂ) * f x * e x y‖) ^ (k + k)) ^ (m + m) :=
        pow_le_pow_left₀ (pow_nonneg hβ0 _) (pow_le_pow_left₀ hβ0 h1 _) _
    _ ≤ (∑ z, signedMass p (halfSigns k) z * ‖∑ y, (r.mass y : ℂ) * e z y‖) ^ (m + m) :=
        pow_le_pow_left₀ (pow_nonneg (Finset.sum_nonneg (fun y _ =>
          mul_nonneg (r.nonneg y) (norm_nonneg _))) _) (h2.trans h3) _
    _ ≤ _ := h4.trans (he.sum_signedMass_mul_norm_pow p r k m).le

/-- The even moment bound with signed sums: the weighted bias to the power
`(k + k) * (m + m)` is at most the operator norm times the Euclidean norms of the laws of
`A` and `B`. -/
theorem perfect.bias_pow_le (he : perfect e) (p : Law G) (r : Law D) (f : G → ℂ) (g : D → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (k m : ℕ) :
    ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ ^ ((k + k) * (m + m)) ≤
      √(Fintype.card D) * √(∑ z, signedMass p (halfSigns k) z ^ 2) *
        √(∑ w, signedMass r (halfSigns m) w ^ 2) :=
  (he.bias_pow_le_signed p r f g hf hg k m).trans (he.norm_sum_real_mul_le _ _)

/-- The moment bound of Section 5 in terms of collision probabilities: for even `t₁, t₂` the
weighted bias to the power `t₁ t₂` is at most `|G|^(1/2)` times the Euclidean norms of the
laws of the sums of `t₁` and `t₂` independent draws. -/
theorem perfect.bias_pow_le_collision (he : perfect e) (p : Law G) (r : Law D) (f : G → ℂ)
    (g : D → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) {t₁ t₂ : ℕ} (h₁ : Even t₁)
    (h₂ : Even t₂) :
    ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ ^ (t₁ * t₂) ≤
      √(Fintype.card G) * √(∑ z, sumMass (fun _ : Fin t₁ => p) z ^ 2) *
        √(∑ w, sumMass (fun _ : Fin t₂ => r) w ^ 2) := by
  obtain ⟨k, rfl⟩ := h₁
  obtain ⟨m, rfl⟩ := h₂
  rw [he.card_eq, ← sum_signedMass_sq p (halfSigns k), ← sum_signedMass_sq r (halfSigns m)]
  exact he.bias_pow_le p r f g hf hg k m

end Moments

/-! ### Collision entropy in bits -/

/-- Two to the power `bits x / 2` is the square root of `x` for positive `x`. -/
theorem two_rpow_bits_div_two {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ (bits x / 2) = √x := by
  rw [Real.sqrt_eq_rpow, ← rpow_bits hx, ← Real.rpow_mul zero_le_two, rpow_bits hx]
  ring_nf

section Collision

variable [Fintype G] [Fintype D] {e : G → D → ℂ}

/-- The moment bound of Section 5 in bits: for even `t₁, t₂` the weighted bias to the power
`t₁ t₂` is at most `2 ^ ((n - H₂(t₁ X) - H₂(t₂ Y)) / 2)`. -/
theorem perfect.bias_pow_le_rpow (he : perfect e) (p : Law G) (r : Law D) (f : G → ℂ)
    (g : D → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) {t₁ t₂ : ℕ} (h₁ : Even t₁)
    (h₂ : Even t₂) :
    ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ ^ (t₁ * t₂) ≤
      (2 : ℝ) ^ ((bits (Fintype.card G) - -bits (∑ z, sumMass (fun _ : Fin t₁ => p) z ^ 2) -
        -bits (∑ w, sumMass (fun _ : Fin t₂ => r) w ^ 2)) / 2) := by
  have hG : Nonempty G := ⟨0⟩
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hc₁ := sum_sq_mass_pos (sumLaw (fun _ : Fin t₁ => p))
  have hc₂ := sum_sq_mass_pos (sumLaw (fun _ : Fin t₂ => r))
  simp only [sumLaw_mass] at hc₁ hc₂
  have hexp : (bits (Fintype.card G) - -bits (∑ z, sumMass (fun _ : Fin t₁ => p) z ^ 2) -
      -bits (∑ w, sumMass (fun _ : Fin t₂ => r) w ^ 2)) / 2 =
      bits (Fintype.card G) / 2 + bits (∑ z, sumMass (fun _ : Fin t₁ => p) z ^ 2) / 2 +
        bits (∑ w, sumMass (fun _ : Fin t₂ => r) w ^ 2) / 2 := by ring
  rw [hexp, Real.rpow_add two_pos, Real.rpow_add two_pos, two_rpow_bits_div_two hN,
    two_rpow_bits_div_two hc₁, two_rpow_bits_div_two hc₂]
  exact he.bias_pow_le_collision p r f g hf hg h₁ h₂

/-- The bound (5.1): if the sums of `t₁` and `t₂` independent draws have collision entropy at
least `3n/4`, the weighted bias to the power `t₁ t₂` is at most `2 ^ (-n/4)`. -/
theorem perfect.bias_pow_le_quarter (he : perfect e) (p : Law G) (r : Law D) (f : G → ℂ)
    (g : D → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) {t₁ t₂ : ℕ} (h₁ : Even t₁)
    (h₂ : Even t₂)
    (hX : 3 * bits (Fintype.card G) / 4 ≤ -bits (∑ z, sumMass (fun _ : Fin t₁ => p) z ^ 2))
    (hY : 3 * bits (Fintype.card G) / 4 ≤ -bits (∑ w, sumMass (fun _ : Fin t₂ => r) w ^ 2)) :
    ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ ^ (t₁ * t₂) ≤
      (2 : ℝ) ^ (-bits (Fintype.card G) / 4) :=
  (he.bias_pow_le_rpow p r f g hf hg h₁ h₂).trans
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))

/-- The log size bound used in the descent: bias at least `2 ^ (-h)` together with collision
entropy at least `3n/4` for the sums of `t₁` and `t₂` draws forces `n ≤ 4 h t₁ t₂`. -/
theorem perfect.bits_card_le (he : perfect e) (p : Law G) (r : Law D) (f : G → ℂ)
    (g : D → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) {t₁ t₂ : ℕ} (h₁ : Even t₁)
    (h₂ : Even t₂)
    (hX : 3 * bits (Fintype.card G) / 4 ≤ -bits (∑ z, sumMass (fun _ : Fin t₁ => p) z ^ 2))
    (hY : 3 * bits (Fintype.card G) / 4 ≤ -bits (∑ w, sumMass (fun _ : Fin t₂ => r) w ^ 2))
    {h : ℝ} (hb : (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖) :
    bits (Fintype.card G) ≤ 4 * h * t₁ * t₂ := by
  have hq := he.bias_pow_le_quarter p r f g hf hg h₁ h₂ hX hY
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-h) := Real.rpow_nonneg zero_le_two _
  have h1 : ((2 : ℝ) ^ (-h)) ^ (t₁ * t₂) ≤ (2 : ℝ) ^ (-bits (Fintype.card G) / 4) :=
    (pow_le_pow_left₀ h0 hb _).trans hq
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
    Real.rpow_le_rpow_left_iff one_lt_two] at h1
  push_cast at h1
  nlinarith

end Collision

/-- Translating both arguments: the factorization used to remove annihilators. -/
theorem perfect.add_add {e : G → D → ℂ} (he : perfect e) (x u : G) (y v : D) :
    e (x + u) (y + v) = e x y * e u y * e x v * e u v := by
  rw [he.add_left, he.add_right, he.add_right]
  ring

/-! ### Annihilators and the induced perfect pairing -/

section Annihilator

variable {e : G → D → ℂ}

/-- The annihilator `V^⊥` in the first group of a subgroup `V` of the second group. -/
def perfect.annLeft (he : perfect e) (V : AddSubgroup D) : AddSubgroup G where
  carrier := {x | ∀ y ∈ V, e x y = 1}
  zero_mem' := fun y _ => he.zero_left y
  add_mem' := fun {a b} ha hb y hy => by rw [he.add_left, ha y hy, hb y hy, mul_one]
  neg_mem' := fun {a} ha y hy => by rw [he.neg_left, ha y hy, map_one]

/-- The annihilator `U^⊥` in the second group of a subgroup `U` of the first group. -/
def perfect.annRight (he : perfect e) (U : AddSubgroup G) : AddSubgroup D :=
  he.swap.annLeft U

/-- Membership in the left annihilator. -/
theorem perfect.mem_annLeft (he : perfect e) {V : AddSubgroup D} {x : G} :
    x ∈ he.annLeft V ↔ ∀ y ∈ V, e x y = 1 := Iff.rfl

/-- Membership in the right annihilator. -/
theorem perfect.mem_annRight (he : perfect e) {U : AddSubgroup G} {y : D} :
    y ∈ he.annRight U ↔ ∀ x ∈ U, e x y = 1 := Iff.rfl

/-- The pairing restricted to `U × V` descends to `U/(U ∩ V^⊥) × V/(V ∩ U^⊥)`. -/
def perfect.quotPairing (he : perfect e) (U : AddSubgroup G) (V : AddSubgroup D) :
    (↥U ⧸ (he.annLeft V).addSubgroupOf U) → (↥V ⧸ (he.annRight U).addSubgroupOf V) → ℂ :=
  Quotient.lift₂ (s₁ := QuotientAddGroup.leftRel _) (s₂ := QuotientAddGroup.leftRel _)
    (fun u v => e u v) (by
      intro a₁ b₁ a₂ b₂ ha hb
      have ha' : ∀ y ∈ V, e (-(a₁ : G) + a₂) y = 1 := by
        have h := QuotientAddGroup.leftRel_apply.1 ha
        rw [AddSubgroup.mem_addSubgroupOf] at h
        exact he.mem_annLeft.1 (by simpa using h)
      have hb' : ∀ x ∈ U, e x (-(b₁ : D) + b₂) = 1 := by
        have h := QuotientAddGroup.leftRel_apply.1 hb
        rw [AddSubgroup.mem_addSubgroupOf] at h
        exact he.mem_annRight.1 (by simpa using h)
      have hbV : -(b₁ : D) + b₂ ∈ V := V.add_mem (V.neg_mem b₁.2) b₂.2
      have h1 : (a₂ : G) = a₁ + (-(a₁ : G) + a₂) := by abel
      have h2 : (b₂ : D) = b₁ + (-(b₁ : D) + b₂) := by abel
      rw [h1, h2, he.add_add, ha' _ b₁.2, hb' _ a₁.2, ha' _ hbV]
      ring)

/-- The induced pairing on representatives. -/
theorem perfect.quotPairing_mk (he : perfect e) (U : AddSubgroup G) (V : AddSubgroup D)
    (u : U) (v : V) :
    he.quotPairing U V (u : ↥U ⧸ (he.annLeft V).addSubgroupOf U)
      (v : ↥V ⧸ (he.annRight U).addSubgroupOf V) = e u v := by
  unfold perfect.quotPairing
  rfl

/-- The pairing induced on `U/(U ∩ V^⊥) × V/(V ∩ U^⊥)` is perfect. -/
theorem perfect.quotPairing_perfect (he : perfect e) (U : AddSubgroup G) (V : AddSubgroup D) :
    perfect (he.quotPairing U V) := by
  refine ⟨fun a b => ?_, fun a a' b => ?_, fun a b b' => ?_, fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact he.norm_eq _ _
  · obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨u', rfl⟩ := QuotientAddGroup.mk_surjective a'
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
    rw [← QuotientAddGroup.mk_add, he.quotPairing_mk, he.quotPairing_mk, he.quotPairing_mk,
      AddSubgroup.coe_add, he.add_left]
  · obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
    obtain ⟨v', rfl⟩ := QuotientAddGroup.mk_surjective b'
    rw [← QuotientAddGroup.mk_add, he.quotPairing_mk, he.quotPairing_mk, he.quotPairing_mk,
      AddSubgroup.coe_add, he.add_right]
  · obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    intro y hy
    exact ha (⟨y, hy⟩ : V)
  · obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    intro x hx
    exact hb (⟨x, hx⟩ : U)

/-- The two quotients carrying the induced perfect pairing have the same order. -/
theorem perfect.card_quot_eq (he : perfect e) (U : AddSubgroup G) (V : AddSubgroup D)
    [Fintype (↥U ⧸ (he.annLeft V).addSubgroupOf U)]
    [Fintype (↥V ⧸ (he.annRight U).addSubgroupOf V)] :
    Fintype.card (↥U ⧸ (he.annLeft V).addSubgroupOf U) =
      Fintype.card (↥V ⧸ (he.annRight U).addSubgroupOf V) :=
  (he.quotPairing_perfect U V).card_eq

end Annihilator

end ApproximateDuality
