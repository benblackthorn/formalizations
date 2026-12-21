module

public import PETalk

public section
noncomputable section

open PolylogExtractors.Mosaic renaming test_map → test_label

/-! # Testing the signs of bin discrepancies -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {n m a b ℓ : ℕ}

variable {μ : Word m → WordPair n → ℝ} {ε : ℝ}

/-- Signed mass of one row in one bin. -/
@[expose] def gap (μ : Word m → WordPair n → ℝ) (z z' : Word m)
    (g : Word n → Word a) (σ : Word n → Bool) (x : Word n) (j : Word a) : ℝ :=
  ∑ y, if g y = j then (μ z (x,y) - μ z' (x,y)) *
    (if σ y = true then 1 else -1 : ℝ) else 0

/-- Choose the positive sign at zero. -/
@[expose] def orientation (r : ℝ) : ℝ := sign (0 ≤ r)

theorem orientation_abs (r : ℝ) : r * orientation r = |r| := by
  rcases le_total 0 r with h|h
  · simp [orientation, sign, h, abs_of_nonneg h]
  · rcases h.eq_or_lt with he|he
    · subst r; simp
    · simp [orientation, sign, he.not_ge, abs_of_nonpos h]

/-- One label carries the sign as its first bit. A bound for testing that label
against the left word controls the sum of the absolute bin discrepancies. -/
theorem signed_of_test (z z' : Word m)
    (test : ∀ (send : Word n → Word (a+1)) (P : Word n → Word (a+1) → Prop),
      ∑ s : WordPair n, (μ z s - μ z' s) * sign (P s.1 (send s.2)) ≤ 4*ε)
    (g : Word n → Word a) (σ : Word n → Bool) :
    ∑ x, ∑ j, |gap μ z z' g σ x j| ≤ 4*ε := by
  let send := fun y => prepend (if σ y then 1 else 0) (g y)
  let P := fun (x : Word n) (s : Word (a+1)) =>
    (s 0 = 1 ↔ 0 ≤ gap μ z z' g σ x (fun i => s i.succ))
  have key (x y : Word n) : sign (P x (send y)) =
      (if σ y = true then 1 else -1 : ℝ) * orientation (gap μ z z' g σ x (g y)) := by
    have hf : (fun i : Fin a => (send y) i.succ) = g y := by funext i; rfl
    have hb : send y 0 = if σ y then 1 else 0 := rfl
    unfold P
    rw [hf,hb]
    by_cases hs : σ y = true <;> by_cases ht : 0 ≤ gap μ z z' g σ x (g y) <;>
      simp [hs,ht,orientation,sign]
  have score := test send P
  rw [Fintype.sum_prod_type] at score
  apply le_trans _ score
  apply le_of_eq
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = ∑ j, gap μ z z' g σ x j * orientation (gap μ z z' g σ x j) :=
      sum_congr rfl fun j _ => (orientation_abs _).symm
    _ = _ := by
      unfold gap
      simp only [sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [key]
      simp only [sum_ite_eq, mem_univ, ↓reduceIte, gap, mul_assoc]

theorem Private.signed (h : Private μ (a+1) ε) (z z' : Word m)
    (g : Word n → Word a) (σ : Word n → Bool) :
    ∑ x, ∑ j, |gap μ z z' g σ x j| ≤ 4*ε :=
  signed_of_test z z' (h.test (Nat.succ_pos _) z z') g σ

end PolylogExtractors.SplitState

end

/-! ## Second and fourth moments of a sum with independent signs -/

section

namespace PolylogExtractors.SplitState

open Classical Finset

variable {Y : Type}

private def toggleBit (i : Y) : Equiv.Perm (Y → Bool) where
  toFun σ j := if j = i then !(σ j) else σ j
  invFun σ j := if j = i then !(σ j) else σ j
  left_inv σ := by funext j; by_cases h : j = i <;> simp [h]
  right_inv σ := by funext j; by_cases h : j = i <;> simp [h]

private def signedTerm (a : Y → ℝ) (σ : Y → Bool) (i : Y) : ℝ :=
  a i * (if σ i = true then 1 else -1 : ℝ)

private theorem term_toggle (a : Y → ℝ) (σ : Y → Bool) (i : Y) :
    signedTerm a (toggleBit i σ) i = -signedTerm a σ i := by
  cases h : σ i <;> simp [signedTerm, toggleBit, h]

private theorem term_sq (a : Y → ℝ) (σ : Y → Bool) (i : Y) :
    signedTerm a σ i ^ 2 = a i ^ 2 := by
  cases h : σ i <;> simp [signedTerm, h]

variable [Fintype Y]

private def signedTotal (a : Y → ℝ) (σ : Y → Bool) : ℝ := ∑ i, signedTerm a σ i

private theorem total_toggle (a : Y → ℝ) (σ : Y → Bool) (i : Y) :
    signedTotal a (toggleBit i σ) = signedTotal a σ - 2 * signedTerm a σ i := by
  have h : signedTotal a σ - signedTotal a (toggleBit i σ) = 2 * signedTerm a σ i := by
    unfold signedTotal
    rw [← sum_sub_distrib, Fintype.sum_eq_single i]
    · rw [term_toggle, sub_neg_eq_add, two_mul]
    · intro j hj
      simp [signedTerm, toggleBit, hj]
  linarith only [h]

/-- Pair each assignment with the one that reverses its sign at i. -/
private theorem sum_by_pairs (i : Y) {f g : (Y → Bool) → ℝ}
    (h : ∀ σ, f σ + f (toggleBit i σ) = g σ + g (toggleBit i σ)) :
    (∑ σ, f σ) = ∑ σ, g σ := by
  have e := sum_congr (s₁ := univ) rfl (fun σ _ => h σ)
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp, Equiv.sum_comp] at e
  linarith only [e]

/-- The second moment is exact. In the fourth moment, discarding the
    negative diagonal correction gives the factor three. -/
theorem rad_moments (a : Y → ℝ) :
    let R := fun σ : Y → Bool => ∑ i, a i * (if σ i = true then 1 else -1 : ℝ)
    let Q := ∑ i, a i ^ 2
    let N := (Fintype.card (Y → Bool) : ℝ)
    (∑ σ, R σ ^ 2) = N * Q ∧ (∑ σ, R σ ^ 4) ≤ N * (3 * Q ^ 2) := by
  have second : (∑ σ, signedTotal a σ ^ 2) =
      (Fintype.card (Y → Bool) : ℝ) * ∑ i, a i ^ 2 := by
    calc
      _ = ∑ σ, ∑ i, signedTerm a σ i * signedTotal a σ := by
        refine sum_congr rfl fun σ _ => ?_
        rw [← sum_mul, sq]
        rfl
      _ = ∑ i, ∑ _σ : Y → Bool, a i ^ 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_by_pairs i fun σ => ?_
        rw [term_toggle, total_toggle, ← term_sq a σ i]
        ring
      _ = _ := by rw [sum_comm, sum_const, card_univ, nsmul_eq_mul]
  refine ⟨second, ?_⟩
  calc
    (∑ σ, signedTotal a σ ^ 4) = ∑ σ, ∑ i, signedTerm a σ i * signedTotal a σ ^ 3 := by
      refine sum_congr rfl fun σ _ => ?_
      rw [← sum_mul, pow_succ', ← signedTotal]
    _ = ∑ i, ∑ σ, (3 * a i ^ 2 * signedTotal a σ ^ 2 - 2 * (a i ^ 2) ^ 2) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_by_pairs i fun σ => ?_
      rw [term_toggle, total_toggle, ← term_sq a σ i]
      ring
    _ ≤ ∑ i, ∑ σ, 3 * a i ^ 2 * signedTotal a σ ^ 2 :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => sub_le_self _ (by positivity)
    _ = (Fintype.card (Y → Bool) : ℝ) * (3 * (∑ i, a i ^ 2) ^ 2) := by
      simp only [← mul_sum, second, ← sum_mul]
      ring

end PolylogExtractors.SplitState

end

/-! ## Lower bounds for the mean absolute value of a sum with random signs -/

section

namespace PolylogExtractors.SplitState

open Classical Finset

private theorem quartic_bound (r T : ℝ) (hT : 0 ≤ T) :
    3 * T ^ 2 * r ^ 2 ≤ r ^ 4 + 2 * T ^ 3 * |r| := by
  have h : 3 * T ^ 2 * |r| ^ 2 ≤ (|r| ^ 2) ^ 2 + 2 * T ^ 3 * |r| := by
    linarith only [show 0 ≤ (|r| - T) ^ 2 * |r| * (|r| + 2 * T) by positivity]
  rw [sq_abs, ← pow_mul] at h
  exact h

private theorem lower_of_moments {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (R : Ω → ℝ) (Q : ℝ) (hQ : 0 ≤ Q)
    (moments : (∑ σ, R σ ^ 2) = (Fintype.card Ω : ℝ) * Q ∧
      (∑ σ, R σ ^ 4) ≤ (Fintype.card Ω : ℝ) * (3 * Q ^ 2)) :
    Real.sqrt (Q / 3) ≤ (∑ σ, |R σ|) / (Fintype.card Ω : ℝ) := by
  let m := Real.sqrt (Q / 3)
  have eq : Q = 3 * m ^ 2 := by
    unfold m
    rw [Real.sq_sqrt (by positivity)]
    ring
  change m ≤ _
  rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  rcases eq_or_lt_of_le (show 0 ≤ m from Real.sqrt_nonneg _) with h | h
  · rw [← h, zero_mul]
    exact sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨second, fourth⟩ := moments
  have e := sum_le_sum (s := univ) fun σ _ => quartic_bound (R σ) (3 * m) (by positivity)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, second, eq] at e
  rw [eq] at fourth
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (3 * m) ^ 3 by positivity)
  linarith only [e, fourth]

variable {Y : Type} [Fintype Y]

/-- The mean absolute signed sum controls the Euclidean norm, including
    the zero vector and the empty index set. -/
theorem rad_mean_lower (a : Y → ℝ) :
    Real.sqrt ((∑ y, a y ^ 2) / 3) ≤
      (∑ σ : Y → Bool, |∑ y, a y * (if σ y = true then 1 else -1 : ℝ)|) /
        (Fintype.card (Y → Bool) : ℝ) :=
  lower_of_moments (fun σ : Y → Bool => ∑ y, a y * (if σ y = true then 1 else -1 : ℝ))
    (∑ y, a y ^ 2) (sum_nonneg fun _ _ => sq_nonneg _) (rad_moments a)

private theorem support_cauchy {r : ℝ} (hr : 0 < r) (a w : Y → ℝ) (hw : ∀ y, 0 ≤ w y)
    (hwa : ∀ y, w y ≤ |a y|) :
    (∑ y, w y) ≤ Real.sqrt (r * ((univ.filter fun y => 0 < w y).card : ℝ)) *
      Real.sqrt ((∑ y, a y ^ 2) / r) := by
  let s := univ.filter fun y => 0 < w y
  have hs : (∑ y ∈ s, w y) = ∑ y, w y := by
    refine sum_subset (subset_univ s) fun y hy hn => ?_
    exact le_antisymm (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hy, h⟩)) (hw y)
  have hsq : (∑ y ∈ s, w y ^ 2) ≤ ∑ y, a y ^ 2 := by
    refine le_trans (b := ∑ y ∈ s, a y ^ 2) (sum_le_sum fun y _ => ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun y _ _ => sq_nonneg _)
    rw [← sq_abs (a y)]
    exact pow_le_pow_left₀ (hw y) (hwa y) 2
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) w
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hs] at h
  apply le_of_sq_le_sq _ (by positivity)
  have hQ : 0 ≤ ∑ y, a y ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  refine (h.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))).trans_eq ?_
  unfold s
  field_simp

private theorem cubic_factor {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    (3 / 2 : ℝ) * c * (1 - t * c ^ 2 / 3) * Real.sqrt t ≤ 1 := by
  let x := c * Real.sqrt t
  have hx : 0 ≤ x := by unfold x; positivity
  calc
    _ = (3 * x - x ^ 3) / 2 := by
      unfold x
      rw [mul_pow, pow_succ (Real.sqrt _), Real.sq_sqrt (by positivity)]
      ring
    _ ≤ 1 := by linarith only [show 0 ≤ (x - 1) ^ 2 * (x + 2) by positivity]

/-- A common support estimate for the one-sign and two-sign second moments. -/
theorem support_estimate {r : ℝ} (hr : 0 < r) (a w : Y → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ y, 0 ≤ w y) (hwa : ∀ y, w y ≤ |a y|) :
    (3 / 2 : ℝ) * c * (1 - r * ((univ.filter fun y => 0 < w y).card : ℝ) * c ^ 2 / 3) *
      (∑ y, w y) ≤ Real.sqrt ((∑ y, a y ^ 2) / r) := by
  let t := ((univ.filter fun y => 0 < w y).card : ℝ)
  rcases le_total 0 ((3 / 2 : ℝ) * c * (1 - r * t * c ^ 2 / 3)) with h | h
  · refine (mul_le_mul_of_nonneg_left (support_cauchy hr a w hw hwa) h).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _)
      (cubic_factor hc (mul_nonneg hr.le (Nat.cast_nonneg _)))
  · exact (mul_nonpos_of_nonpos_of_nonneg h (sum_nonneg fun y _ => hw y)).trans
      (Real.sqrt_nonneg _)

/-- A support-sensitive bound in terms of any nonnegative lower weights. -/
theorem rad_support_lower (a w : Y → ℝ) {c : ℝ} (hc : 0 ≤ c) (hw : ∀ y, 0 ≤ w y)
    (hwa : ∀ y, w y ≤ |a y|) :
    (3 / 2 : ℝ) * c * (1 - ((univ.filter fun y => 0 < w y).card : ℝ) * c ^ 2) *
      (∑ y, w y) ≤
      (∑ σ : Y → Bool, |∑ y, a y * (if σ y = true then 1 else -1 : ℝ)|) /
        (Fintype.card (Y → Bool) : ℝ) := by
  refine le_trans ?_ (rad_mean_lower a)
  convert support_estimate (r := 3) (by norm_num) a w hc hw hwa using 1
  ring

end PolylogExtractors.SplitState

end

/-! ## A signed row after a random choice of labels -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {I : Type} [Fintype I] {n a : ℕ}

private def population (s : Finset I) (g : I → Word a) (j : Word a) : ℝ :=
  ∑ z ∈ s, if g z = j then 1 else 0

/-- The label of a fixed point contains at most one diagonal contribution. -/
private theorem population_bound (a : ℕ) (s : Finset I) (y : I) :
    avg (fun g : I → Word a => population s g (g y)) ≤ 1 + (s.card : ℝ) / 2 ^ a := by
  unfold population
  rw [Avg.sum]
  refine (sum_le_sum (fun z _ => collision (m := a) z y)).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  refine add_le_add ?_ le_rfl
  rw [sum_ite_eq']
  split <;> norm_num

private theorem label_bound (g : I → Word a) (j : Word a) (w w' : I → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hw : ∀ y, 0 ≤ w y) (hd : ∀ y, 0 < w y → w' y = 0) :
    marginalLaw w g j * ((3 / 2 : ℝ) * c *
      (1 - population (univ.filter fun y => 0 < w y) g j * c ^ 2)) ≤
      avg fun σ : I → Bool =>
        |∑ y, if g y = j then (w y - w' y) * (if σ y = true then 1 else -1 : ℝ) else 0| := by
  let u := fun y => if g y = j then w y else 0
  let v := fun y => if g y = j then w y - w' y else 0
  have hu (y : I) : 0 ≤ u y := by
    by_cases h : g y = j <;> simp [u, h, hw]
  have huv (y : I) : u y ≤ |v y| := by
    by_cases h : g y = j
    · rcases eq_or_lt_of_le (hw y) with hy | hy
      · simp [u, h, ← hy]
      · simp [u, v, h, hd y hy, abs_of_pos hy]
    · simp [u, v, h]
  have count : ((univ.filter fun y => 0 < u y).card : ℝ) =
      population (univ.filter fun y => 0 < w y) g j := by
    have e : (univ.filter fun y => 0 < u y) =
        (univ.filter fun y => 0 < w y).filter fun y => g y = j := by
      ext y
      by_cases h : g y = j <;> simp [u, h]
    rw [e, population, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have mass : marginalLaw w g j = ∑ y, u y := by
    unfold marginalLaw
    refine sum_congr rfl fun y _ => ?_
    by_cases h : g y = j <;> simp [u, h]
  have bound := rad_support_lower v u hc hu huv
  rw [count, mul_comm _ (∑ y, u y)] at bound
  rw [mass]
  simpa only [avg, v, ite_mul, zero_mul] using bound

/-- Move each label's weight back to its points before averaging the label
    population. This keeps the weight of each point fixed during sampling. -/
private theorem full_row_lower (a : ℕ) (w w' : I → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ y, 0 ≤ w y) (hd : ∀ y, 0 < w y → w' y = 0) :
    (3 / 2 : ℝ) * c * (∑ y, w y) *
      (1 - c ^ 2 * (1 + ((univ.filter fun y => 0 < w y).card : ℝ) / 2 ^ a)) ≤
      avg (fun g : I → Word a => avg fun σ : I → Bool => ∑ j,
        |∑ y, if g y = j then (w y - w' y) * (if σ y = true then 1 else -1 : ℝ) else 0|) := by
  let s := univ.filter fun y => 0 < w y
  let K := (3 / 2 : ℝ) * c
  have hK : 0 ≤ K := by unfold K; positivity
  calc
    _ = ∑ y, w y * (K * (1 - c ^ 2 * (1 + (s.card : ℝ) / 2 ^ a))) := by
      rw [← sum_mul]
      unfold s K
      ring
    _ ≤ avg (fun g : I → Word a =>
          ∑ y, w y * (K * (1 - population s g (g y) * c ^ 2))) := by
      rw [Avg.sum]
      refine sum_le_sum fun y _ => ?_
      rw [Avg.cmul, Avg.cmul, Avg.sub, Avg.const, Avg.mulc, mul_comm (c ^ 2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (population_bound a s y) (sq_nonneg c)) 1) hK) (hw y)
    _ ≤ _ := by
      refine Avg.mono fun g => ?_
      rw [← test_label w g (fun j => K * (1 - population s g j * c ^ 2)), Avg.sum]
      exact sum_le_sum fun j _ => label_bound g j w w' hc hw hd

/-- A lower bound on the mass of the first row suffices. The second row
    need only vanish on the positive support of the first. -/
theorem contrast_row_lower (a : ℕ) (w w' : Word n → ℝ) {c τ : ℝ} (hc : 0 ≤ c)
    (hw : ∀ y, 0 ≤ w y) (hd : ∀ y, 0 < w y → w' y = 0)
    (hτ : 0 ≤ τ) (hW : τ ≤ ∑ y, w y) :
    (3 / 2 : ℝ) * c * τ *
      (1 - c ^ 2 * (1 + ((univ.filter fun y => 0 < w y).card : ℝ) / 2 ^ a)) ≤
      avg (fun g : Word n → Word a => avg fun σ : Word n → Bool => ∑ j,
        |∑ y, if g y = j then (w y - w' y) * (if σ y = true then 1 else -1 : ℝ) else 0|) := by
  rcases le_total 0 (1 - c ^ 2 * (1 + ((univ.filter fun y => 0 < w y).card : ℝ) / 2 ^ a))
    with h | h
  · have lower := full_row_lower a w w' hc hw hd
    rw [Subsingleton.elim (fun x y : Word n => propDecidable (x = y))
      (inferInstance : DecidableEq (Word n))] at lower
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by positivity)) h).trans lower
  · refine le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) ?_
    exact Avg.nonneg fun _ => Avg.nonneg fun _ => sum_nonneg fun _ _ => abs_nonneg _

end PolylogExtractors.SplitState

end
