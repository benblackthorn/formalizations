module

public import ConductorDescent.Boundary.Roots
import ConductorDescent.Boundary.Trace
import Mathlib.Algebra.BigOperators.Field

/-!
# Comparing two short sums

Let `X` and `Y` be multisets of `k`th roots, with `X.card` below the least prime divisor of `k`.
If a letter `a` occurs less often in `Y` than in `X`
although their sums agree, divide both sums by `a` and take normalized traces.
Each copy of `a` contributes one. The bounds on all other contributions give
the shortage inequality. If `k` has only one prime factor, they rule
out a shortage altogether.
-/

public section

namespace ConductorDescent.Boundary

universe u v

/-- Every occurrence in `X` lies in the alphabet `μₖ`. -/
@[expose]
def AllLetters (k : ℕ) (X : Multiset ℂ) : Prop := ∀ z ∈ X, IsLetter k z

@[simp] theorem card_rowBag {I : Type u} [Fintype I] (A : I → ℂ) :
    (rowBag A).card = Fintype.card I := by simp [rowBag]

theorem letters_rowBag {I : Type u} [Fintype I] {k : ℕ} (A : I → ℂ) (h : IsRow k A) :
    AllLetters k (rowBag A) := by
  intro z hz
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
  exact h i

@[simp] theorem card_cycleBag (q : ℕ) (θ : ℂ) : (cycleBag q θ).card = q := by
  simp [cycleBag]

/-- A decomposition into translated cycles of prime lengths dividing `k`.
Multiset addition partitions occurrences, allowing coincident cycles. -/
inductive Cycles (k : ℕ) : Multiset ℂ → Prop where
  | nil : Cycles k 0
  | cons (q : ℕ) (θ : ℂ) (hq : q.Prime) (dv : q ∣ k) (phase : IsLetter k θ) {Y : Multiset ℂ}
      (tail : Cycles k Y) : Cycles k (cycleBag q θ + Y)

private theorem Cycles.lower {k : ℕ} {X : Multiset ℂ} (h : Cycles k X) :
    X = 0 ∨ k.minFac ≤ X.card := by
  cases h with
  | nil => exact .inl rfl
  | cons q θ hq dv phase tail =>
    right
    rw [Multiset.card_add, card_cycleBag]
    exact (Nat.minFac_le_of_dvd hq.two_le dv).trans (Nat.le_add_right _ _)

/-- At length less than twice the smallest prime a nonempty decomposition is one cycle. -/
theorem Cycles.one_if_short {k : ℕ} {X : Multiset ℂ} (h : Cycles k X)
    (nz : 0 < X.card) (short : X.card < 2 * k.minFac) :
    ∃ q θ, q.Prime ∧ q ∣ k ∧ IsLetter k θ ∧ X = cycleBag q θ := by
  cases h with
  | nil => simp at nz
  | cons q θ hq dv phase tail =>
    have low := Nat.minFac_le_of_dvd hq.two_le dv
    rcases tail.lower with he | le
    · exact ⟨q, θ, hq, dv, phase, by rw [he, add_zero]⟩
    · rw [Multiset.card_add, card_cycleBag] at short
      omega

/-- In an odd alphabet, the length of that single cycle is odd. -/
theorem Cycles.odd_of_short {k : ℕ} {X : Multiset ℂ} (odd : Odd k) (h : Cycles k X)
    (nz : 0 < X.card) (short : X.card < 2 * k.minFac) : Odd X.card := by
  obtain ⟨q, θ, prime, dv, _, rfl⟩ := h.one_if_short nz short
  rw [card_cycleBag]
  exact Odd.of_dvd_nat odd dv

/-- The smallest prime divisor of `k` strictly above `p`. -/
structure NextPrime (k p q : ℕ) : Prop where
  prime : q.Prime
  dvd : q ∣ k
  lt : p < q
  least : ∀ r, r.Prime → r ∣ k → p < r → q ≤ r

private theorem equal_sums_transport {I : Type u} {J : Type v} [Fintype I] [Fintype J]
    {k u : ℕ} [NeZero k] (cop : u.Coprime k) (A : I → ℂ) (B : J → ℂ)
    (hA : IsRow k A) (hB : IsRow k B) (H : (∑ i, A i) = ∑ j, B j) :
    (∑ i, (A i) ^ u) = ∑ j, (B j) ^ u := by
  let w := Sum.elim A B
  let c : I ⊕ J → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)
  have legal (i : I ⊕ J) : IsLetter k (w i) := by
    cases i with
    | inl j => exact hA j
    | inr j => exact hB j
  have R := root_primitive k (NeZero.ne k)
  choose e _ he using fun i => R.eq_pow_of_pow_eq_one (legal i)
  have src : (∑ i, (c i : ℂ) * root k ^ e i) = 0 := by
    simp [he, Fintype.sum_sum_type, c, w, H]
  have tgt (i : I ⊕ J) : (root k ^ u) ^ e i = w i ^ u := by rw [pow_right_comm, he]
  have h := signed_power_sum_transfer R (R.pow_of_coprime u cop) e c src
  simpa [tgt, Fintype.sum_sum_type, c, w, sub_eq_zero, ← sub_eq_add_neg] using h

private theorem bag_word (X : Multiset ℂ) : ∃ n : ℕ, ∃ w : Fin n → ℂ, rowBag w = X := by
  refine ⟨X.toList.length, X.toList.get, ?_⟩
  rw [rowBag, Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

private theorem two_values (a : ℂ) (C D : ℝ) (X : Multiset ℂ) [DecidableEq ℂ] :
    (X.map (fun z => if z = a then C else D)).sum =
      (X.count a : ℝ) * C + ((X.card : ℝ) - X.count a) * D := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons b S ih =>
    by_cases hh : b = a
    · subst b
      simp [ih]
      ring
    · simp [hh, Ne.symm hh, ih]
      ring

private noncomputable def meanRatio (k : ℕ) [NeZero k] (a z : ℂ) : ℝ :=
  (rootUnitMean k (z / a)).re

private theorem ratio_row {k : ℕ} {a : ℂ} (ha : IsLetter k a)
    {n : ℕ} {f : Fin n → ℂ} (hf : AllLetters k (rowBag f)) :
    IsRow k (fun i => f i / a) := by
  intro i
  change (f i / a) ^ k = 1
  rw [div_pow, hf _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)), ha, div_one]

private theorem ratio_mean_eq {k : ℕ} [NeZero k] {a : ℂ} (ha : IsLetter k a)
    {X Y : Multiset ℂ} (hx : AllLetters k X) (hy : AllLetters k Y) (he : X.sum = Y.sum) :
    (X.map (meanRatio k a)).sum = (Y.map (meanRatio k a)).sum := by
  obtain ⟨_, f, rfl⟩ := bag_word X
  obtain ⟨_, g, rfl⟩ := bag_word Y
  have ev (u : (ZMod k)ˣ) : (∑ i, rootUnitPower (f i / a) u) = ∑ i, rootUnitPower (g i / a) u := by
    apply equal_sums_transport (ZMod.val_coe_unit_coprime u) _ _ (ratio_row ha hx) (ratio_row ha hy)
    rw [← Finset.sum_div, ← Finset.sum_div]
    exact congrArg (· / a) he
  have e : (∑ i, rootUnitMean k (f i / a)) = ∑ i, rootUnitMean k (g i / a) := by
    simp only [rootUnitMean, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [ev]
    rw [Finset.sum_comm]
  have r := congrArg Complex.re e
  simp only [Complex.re_sum] at r
  simpa only [meanRatio, rowBag, Multiset.map_map, Function.comp_def, Finset.sum] using r

/-- On removing the contribution of the common copies of `a`, the trace of
`X / a` is at least `(p - |X|) / (p - 1)`. -/
private theorem shortage_lower {k p : ℕ} [NeZero k] (least : p = k.minFac) (pp : p.Prime)
    {X Y : Multiset ℂ} (hx : AllLetters k X) (hy : AllLetters k Y)
    (xs : X.card < p) (eq : X.sum = Y.sum) {a : ℂ} (diff : Y.count a < X.count a) :
    ((p - X.card : ℕ) : ℝ) ≤
      ((p - 1 : ℕ) : ℝ) * ((Y.map (meanRatio k a)).sum - Y.count a) := by
  have ha := hx a (Multiset.count_pos.mp (Nat.zero_lt_of_lt diff))
  have nz := letter_ne_zero (NeZero.ne k) ha
  let P : ℝ := (p - 1 : ℕ)
  have P0 : 0 < P := Nat.cast_pos.mpr (Nat.sub_pos_of_lt pp.one_lt)
  have mi : ∀ r, r.Prime → r ∣ k → p ≤ r :=
    fun _ rp dv => least ▸ Nat.minFac_le_of_dvd rp.two_le dv
  have low := Multiset.sum_map_le_sum_map (s := X)
    (fun z => if z = a then P else -1) (fun z => P * meanRatio k a z) (by
      intro z hz
      split_ifs with h
      · simp [meanRatio, h, nz, root_unit_mean_one]
      · have rr : (z / a) ^ k = 1 := by rw [div_pow, hx z hz, ha, div_one]
        have w := root_unit_mean_re_lower rr (mt (div_eq_one_iff_eq nz).mp h) pp.one_lt mi
        exact ((div_le_iff₀ P0).mp w).trans_eq (mul_comm _ _))
  rw [two_values, Multiset.sum_map_mul_left, ratio_mean_eq ha hx hy eq] at low
  have d : (Y.count a : ℝ) + 1 ≤ X.count a := by exact_mod_cast diff
  have a1 : (1 : ℝ) ≤ X.count a := by exact_mod_cast Nat.zero_lt_of_lt diff
  have margin := mul_nonneg P0.le (sub_nonneg.mpr d)
  have pval : (p : ℝ) = P + 1 := by
    dsimp [P]
    exact_mod_cast (Nat.sub_add_cancel pp.pos).symm
  rw [Nat.cast_sub xs.le, pval]
  linarith only [low, a1, margin]

private theorem shortage_upper {k : ℕ} [NeZero k] {a : ℂ} (ha : IsLetter k a)
    {Y : Multiset ℂ} (hy : AllLetters k Y) (c : ℝ) (hc : 0 ≤ c)
    (upper : ∀ z : ℂ, z ^ k = 1 → z ≠ 1 → (rootUnitMean k z).re ≤ c) :
    (Y.map (meanRatio k a)).sum - Y.count a ≤ Y.card * c := by
  have nz := letter_ne_zero (NeZero.ne k) ha
  have high := Multiset.sum_map_le_sum_map (s := Y) (meanRatio k a)
    (fun z => if z = a then 1 else c) (by
      intro z hz
      split_ifs with h
      · simp [meanRatio, h, nz, root_unit_mean_one]
      · exact upper (z / a) (by rw [div_pow, hy z hz, ha, div_one])
          (mt (div_eq_one_iff_eq nz).mp h))
  rw [two_values] at high
  linarith only [high, mul_nonneg (Nat.cast_nonneg (α := ℝ) (Y.count a)) hc]

/-- When `p < q` are the two smallest prime divisors, any deficiency
in `Y` forces a lower bound on its total number of terms. -/
theorem shortage_bound {k p q : ℕ} (hk : 0 < k) (least : p = k.minFac) (pp : p.Prime)
    (next : NextPrime k p q) {X Y : Multiset ℂ} (hx : AllLetters k X) (hy : AllLetters k Y)
    (xs : X.card < p) (eq : X.sum = Y.sum) (miss : ¬ X ≤ Y) :
    (p - X.card) * (q - 1) ≤ Y.card := by
  have : NeZero k := ⟨hk.ne'⟩
  simp only [Multiset.le_iff_count, not_forall, not_le] at miss
  obtain ⟨a, diff⟩ := miss
  have ha := hx a (Multiset.count_pos.mp (Nat.zero_lt_of_lt diff))
  let P : ℝ := (p - 1 : ℕ)
  let Q : ℝ := (q - 1 : ℕ)
  have P0 : 0 < P := Nat.cast_pos.mpr (Nat.sub_pos_of_lt pp.one_lt)
  have Q0 : 0 < Q := Nat.cast_pos.mpr (Nat.sub_pos_of_lt next.prime.one_lt)
  have mi : ∀ r, r.Prime → r ∣ k → p ≤ r :=
    fun _ rp dv => least ▸ Nat.minFac_le_of_dvd rp.two_le dv
  have se : ∀ r s, r.Prime → s.Prime → r ∣ k → s ∣ k → r < s → q ≤ s :=
    fun r s pr ps dr ds lt => next.least s ps ds (lt_of_le_of_lt (mi r pr dr) lt)
  have low := shortage_lower least pp hx hy xs eq diff
  have high := shortage_upper ha hy (1 / (P * Q)) (by positivity)
    (fun _ h ne => root_unit_mean_re_upper h ne pp.one_lt next.prime.one_lt mi se)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (mul_pos P0 Q0)] at high
  have h : ((p - X.card : ℕ) : ℝ) * Q ≤ Y.card := by
    refine (mul_le_mul_of_nonneg_right low Q0.le).trans ?_
    rwa [mul_comm P, mul_assoc]
  dsimp [Q] at h
  exact_mod_cast h

/-- Below the shortage bound the smaller list is contained in the other.
For a prime power the final hypothesis is empty. -/
theorem contain_if_small {k p : ℕ} (hk : 0 < k) (least : p = k.minFac) (pp : p.Prime)
    (X Y : Multiset ℂ) (hx : AllLetters k X) (hy : AllLetters k Y) (size : X.card < p)
    (eq : X.sum = Y.sum) (small : ∀ q, NextPrime k p q → Y.card < (p - X.card) * (q - 1)) :
    X ≤ Y := by
  classical
  by_contra miss
  by_cases h : ∃ q, q.Prime ∧ q ∣ k ∧ p < q
  · let q := Nat.find h
    obtain ⟨qp, qk, pq⟩ := Nat.find_spec h
    have next : NextPrime k p q := ⟨qp, qk, pq, fun _ rp rd hr => Nat.find_min' h ⟨rp, rd, hr⟩⟩
    exact (small q next).not_ge (shortage_bound hk least pp next hx hy size eq miss)
  have only (r : ℕ) (rp : r.Prime) (rk : r ∣ k) : r = p :=
    le_antisymm (le_of_not_gt fun lt => h ⟨r, rp, rk, lt⟩)
      (least ▸ Nat.minFac_le_of_dvd rp.two_le rk)
  have unique : ∀ r s, r.Prime → s.Prime → r ∣ k → s ∣ k → r = s :=
    fun r s rp sp rk sk => (only r rp rk).trans (only s sp sk).symm
  have : NeZero k := ⟨hk.ne'⟩
  simp only [Multiset.le_iff_count, not_forall, not_le] at miss
  obtain ⟨a, diff⟩ := miss
  have ha := hx a (Multiset.count_pos.mp (Nat.zero_lt_of_lt diff))
  have low := shortage_lower least pp hx hy size eq diff
  have high := shortage_upper ha hy 0 le_rfl
    (fun _ h ne => root_unit_mean_re_nonpos h ne unique)
  rw [mul_zero] at high
  have pos : 0 < ((p - X.card : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt size
  exact pos.not_ge (low.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) high))

end ConductorDescent.Boundary
