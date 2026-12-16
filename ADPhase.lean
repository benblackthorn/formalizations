module

public import ADGrowth
public import ADCharacters
public import ADDescent
import ADCosets
import Mathlib.Algebra.Polynomial.Roots

/-! # Fixing the phases for small bias exponent

The final step of the proof of Theorem 1.2 for `0 < h < 1` (Section 5.2). On a product of
cosets with orthogonal directions the pairing is a row phase times a column phase, and fixing
one value of each phase leaves a constant rectangle. When `L ≥ 1/4` a most likely value costs
at most `log q` bits per side. Otherwise the unweighted bias is close to one, so one value of
the pairing carries all but `O(q² h)` of the mass: distinct `q`-th roots of unity are separated
by `1/q`. Averaging over the other side then gives values of both phases that lose `O(L)` bits.
-/

public section
noncomputable section

namespace ApproximateDuality

open scoped ComplexConjugate
open Classical

/-! ### Separation of roots of unity -/

/-- Telescoping along powers: `‖1 - z^k‖ ≤ k ‖1 - z‖` on the unit circle. -/
theorem norm_one_sub_pow_le {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    ‖1 - z ^ k‖ ≤ k * ‖1 - z‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 1 - z ^ (k + 1) = (1 - z ^ k) + z ^ k * (1 - z) := by ring
    rw [h]
    calc ‖(1 - z ^ k) + z ^ k * (1 - z)‖ ≤ ‖1 - z ^ k‖ + ‖z ^ k * (1 - z)‖ := norm_add_le _ _
      _ = ‖1 - z ^ k‖ + ‖1 - z‖ := by rw [norm_mul, norm_pow, hz, one_pow, one_mul]
      _ ≤ k * ‖1 - z‖ + ‖1 - z‖ := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * ‖1 - z‖ := by push_cast; ring

/-- A `q`-th root of unity other than one is at distance at least `1 / q` from one. Its
powers sum to zero, so the distances `‖1 - z^k‖` for `k < q` sum to at least `q`, and each is
at most `q ‖1 - z‖`. -/
theorem one_le_mul_norm_one_sub {q : ℕ} (hq : 0 < q) {z : ℂ} (hz : ‖z‖ = 1) (hzq : z ^ q = 1)
    (hz1 : z ≠ 1) : 1 ≤ q * ‖1 - z‖ := by
  have hgeom : ∑ k ∈ Finset.range q, z ^ k = 0 := by
    have h := geom_sum_mul z q
    rw [hzq, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hz1)
  have hsum : ∑ k ∈ Finset.range q, (1 - z ^ k) = q := by
    rw [Finset.sum_sub_distrib, hgeom]
    simp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have key : (q : ℝ) * 1 ≤ q * (q * ‖1 - z‖) := by
    calc (q : ℝ) * 1 = ‖∑ k ∈ Finset.range q, (1 - z ^ k)‖ := by
          rw [hsum, mul_one, Complex.norm_natCast]
      _ ≤ ∑ k ∈ Finset.range q, ‖1 - z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range q, (q * ‖1 - z‖) := Finset.sum_le_sum fun k hk =>
          (norm_one_sub_pow_le hz k).trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.mem_range.1 hk).le) (norm_nonneg _))
      _ = q * (q * ‖1 - z‖) := by simp
  exact le_of_mul_le_mul_left key hq'

/-- Distinct `q`-th roots of unity are at distance at least `1 / q`. -/
theorem one_le_mul_norm_sub_of_pow_eq_one {q : ℕ} (hq : 0 < q) {ζ ζ' : ℂ} (h1 : ‖ζ‖ = 1)
    (h1' : ‖ζ'‖ = 1) (hq1 : ζ ^ q = 1) (hq1' : ζ' ^ q = 1) (hne : ζ ≠ ζ') :
    1 ≤ q * ‖ζ - ζ'‖ := by
  have h0 : ζ ≠ 0 := by
    intro h
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  have hz : ‖ζ' / ζ‖ = 1 := by rw [norm_div, h1, h1', div_one]
  have hzq : (ζ' / ζ) ^ q = 1 := by rw [div_pow, hq1, hq1', div_one]
  have hz1 : ζ' / ζ ≠ 1 := fun h => hne ((div_eq_one_iff_eq h0).1 h).symm
  have hdist : ‖ζ - ζ'‖ = ‖1 - ζ' / ζ‖ := by
    rw [show ζ - ζ' = ζ * (1 - ζ' / ζ) by field_simp, norm_mul, h1, one_mul]
  rw [hdist]
  exact one_le_mul_norm_one_sub hq hz hzq hz1

/-! ### Concentration of a phase with bias close to one -/

/-- The variance of a unit-modulus variable is one minus the squared modulus of its mean. -/
theorem sum_mul_norm_sub_mean_sq {I : Type} [Fintype I] (ω : I → ℝ) (hω1 : ∑ i, ω i = 1)
    (φ : I → ℂ) (hφ : ∀ i, ‖φ i‖ = 1) :
    ∑ i, ω i * ‖φ i - ∑ j, (ω j : ℂ) * φ j‖ ^ 2 = 1 - ‖∑ j, (ω j : ℂ) * φ j‖ ^ 2 := by
  have hre : ∀ c : ℂ, ∑ i, ω i * (φ i * c).re = ((∑ j, (ω j : ℂ) * φ j) * c).re := fun c => by
    rw [Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, Complex.re_ofReal_mul]
  have hm : ((∑ j, (ω j : ℂ) * φ j) * conj (∑ j, (ω j : ℂ) * φ j)).re =
      ‖∑ j, (ω j : ℂ) * φ j‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hterm : ∀ i, ω i * ‖φ i - ∑ j, (ω j : ℂ) * φ j‖ ^ 2 =
      ω i + ω i * ‖∑ j, (ω j : ℂ) * φ j‖ ^ 2 -
        2 * (ω i * (φ i * conj (∑ j, (ω j : ℂ) * φ j)).re) := by
    intro i
    rw [← Complex.normSq_eq_norm_sq (φ i - ∑ j, (ω j : ℂ) * φ j), Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hφ, one_pow]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hre,
    hm, hω1]
  ring

/-- If a unit-modulus variable takes `q`-th roots of unity as values, a single value carries
all but `4 q² (1 - ‖mean‖²)` of the mass. Take the value closest to the mean: any other value
is at distance at least `1 / (2q)` from the mean by the separation of roots of unity. -/
theorem exists_concentrated_value {I : Type} [Fintype I] [Nonempty I] {q : ℕ} (hq : 0 < q)
    (ω : I → ℝ) (hω : ∀ i, 0 ≤ ω i) (hω1 : ∑ i, ω i = 1) (φ : I → ℂ)
    (hφ : ∀ i, ‖φ i‖ = 1) (hφq : ∀ i, φ i ^ q = 1) :
    ∃ ζ : ℂ, ∑ i, ω i * (if φ i = ζ then 0 else 1) ≤
      4 * q ^ 2 * (1 - ‖∑ j, (ω j : ℂ) * φ j‖ ^ 2) := by
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun i => ‖φ i - ∑ j, (ω j : ℂ) * φ j‖) Finset.univ_nonempty
  refine ⟨φ i₀, ?_⟩
  rw [← sum_mul_norm_sub_mean_sq ω hω1 φ hφ, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hi
  · rw [mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (hω i) (sq_nonneg _))
  · have hsep := one_le_mul_norm_sub_of_pow_eq_one hq (hφ i) (hφ i₀) (hφq i) (hφq i₀) hi
    have hmi := hmin i (Finset.mem_univ _)
    have htri : ‖φ i - φ i₀‖ ≤ ‖φ i - ∑ j, (ω j : ℂ) * φ j‖ +
        ‖φ i₀ - ∑ j, (ω j : ℂ) * φ j‖ := by
      calc ‖φ i - φ i₀‖ =
            ‖(φ i - ∑ j, (ω j : ℂ) * φ j) - (φ i₀ - ∑ j, (ω j : ℂ) * φ j)‖ := by
            congr 1
            ring
        _ ≤ _ := norm_sub_le _ _
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have h2 : 1 ≤ 2 * q * ‖φ i - ∑ j, (ω j : ℂ) * φ j‖ := by
      nlinarith [mul_le_mul_of_nonneg_left htri hq0, mul_le_mul_of_nonneg_left hmi hq0]
    have h3 : 1 ≤ 4 * q ^ 2 * ‖φ i - ∑ j, (ω j : ℂ) * φ j‖ ^ 2 := by nlinarith
    calc ω i * 1 ≤ ω i * (4 * q ^ 2 * ‖φ i - ∑ j, (ω j : ℂ) * φ j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (hω i)
      _ = 4 * q ^ 2 * (ω i * ‖φ i - ∑ j, (ω j : ℂ) * φ j‖ ^ 2) := by ring

/-! ### Fibres of a phase -/

/-- Pigeonhole over the at most `q` values of a `q`-th root of unity: some value carries at
least a `1/q` share of the mass of `S`. -/
theorem exists_root_fibre {Z : Type} [Fintype Z] {q : ℕ} (hq : 0 < q) (w : Z → ℝ)
    (hw : ∀ z, 0 ≤ w z) (S : Z → Prop) (φ : Z → ℂ) (hφ : ∀ z, φ z ^ q = 1) :
    ∃ c : ℂ, (∑ z, if S z then w z else 0) / q ≤ ∑ z, if S z ∧ φ z = c then w z else 0 := by
  obtain ⟨R, hmem, hcard⟩ : ∃ R : Finset ℂ, (∀ c : ℂ, c ^ q = 1 → c ∈ R) ∧ (R.card : ℝ) ≤ q := by
    refine ⟨(Polynomial.nthRoots q (1 : ℂ)).toFinset, fun c hc => ?_, ?_⟩
    · exact Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots hq).2 hc)
    · have h := (Multiset.toFinset_card_le (Polynomial.nthRoots q (1 : ℂ))).trans
        (Polynomial.card_nthRoots q 1)
      exact_mod_cast h
  have hR : R.Nonempty := ⟨1, hmem 1 (one_pow q)⟩
  have hsplit : ∑ c ∈ R, (∑ z, if S z ∧ φ z = c then w z else 0) =
      ∑ z, if S z then w z else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hS : S z
    · simp [hS, hmem _ (hφ z)]
    · simp [hS]
  have hT : 0 ≤ ∑ z, if S z then w z else 0 := Finset.sum_nonneg fun z _ => by
    split_ifs
    exacts [hw z, le_rfl]
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  by_contra hcon
  push Not at hcon
  have hlt := Finset.sum_lt_sum_of_nonempty hR fun c _ => hcon c
  rw [hsplit, Finset.sum_const, nsmul_eq_mul] at hlt
  have hle : (R.card : ℝ) * ((∑ z, if S z then w z else 0) / q) ≤
      ∑ z, if S z then w z else 0 :=
    (mul_le_mul_of_nonneg_right hcard (div_nonneg hT hq'.le)).trans_eq
      (mul_div_cancel₀ _ hq'.ne')
  linarith

/-- Averaging over the second index. If the joint mass off `{Φ = ζ}` is at most `ε`, some
second index `w₀` in `T` sees the value `ζ` on first-side mass at least `P(S) - ε / P(T)`
within `S`. -/
theorem exists_fine_fibre {Z W : Type} [Fintype Z] [Fintype W] (a : Z → ℝ) (b : W → ℝ)
    (ha : ∀ z, 0 ≤ a z) (hb : ∀ w, 0 ≤ b w) (S : Z → Prop) (T : W → Prop) (Φ : Z → W → ℂ)
    (ζ : ℂ) {ε : ℝ} (hε : ∑ z, ∑ w, a z * b w * (if Φ z w = ζ then 0 else 1) ≤ ε)
    (hT : 0 < ∑ w, if T w then b w else 0) :
    ∃ w₀, T w₀ ∧ (∑ z, if S z then a z else 0) - ε / (∑ w, if T w then b w else 0) ≤
      ∑ z, if S z ∧ Φ z w₀ = ζ then a z else 0 := by
  obtain ⟨w₁, hw₁⟩ : ∃ w, T w := by
    by_contra hnone
    push Not at hnone
    have h0 : (∑ w, if T w then b w else 0) = 0 :=
      Finset.sum_eq_zero fun w _ => ite_eq_right_iff.2 fun hw => (hnone w hw).elim
    linarith
  obtain ⟨w₀, hw₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter T)
    (fun w => ∑ z, if S z ∧ Φ z w = ζ then a z else 0)
    ⟨w₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw₁⟩⟩
  refine ⟨w₀, (Finset.mem_filter.1 hw₀).2, ?_⟩
  have hoff : ∀ w, (∑ z, if S z then a z else 0) - (∑ z, if S z ∧ Φ z w = ζ then a z else 0) ≤
      ∑ z, a z * (if Φ z w = ζ then 0 else 1) := by
    intro w
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hS : S z
    · by_cases hΦ : Φ z w = ζ
      · simp [hS, hΦ]
      · simp [hS, hΦ]
    · by_cases hΦ : Φ z w = ζ
      · simp [hS, hΦ]
      · simp [hS, hΦ, ha z]
  have hlow : ∑ w, (if T w then b w * ((∑ z, if S z then a z else 0) -
      ∑ z, if S z ∧ Φ z w₀ = ζ then a z else 0) else 0) ≤ ε := by
    calc _ ≤ ∑ w, b w * ∑ z, a z * (if Φ z w = ζ then 0 else 1) := by
          refine Finset.sum_le_sum fun w _ => ?_
          split_ifs with hTw
          · refine mul_le_mul_of_nonneg_left ?_ (hb w)
            have hm := hmax w (Finset.mem_filter.2 ⟨Finset.mem_univ _, hTw⟩)
            linarith [hoff w]
          · refine mul_nonneg (hb w) (Finset.sum_nonneg fun z _ => mul_nonneg (ha z) ?_)
            split_ifs <;> norm_num
      _ = ∑ z, ∑ w, a z * b w * (if Φ z w = ζ then 0 else 1) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ε := hε
  have hfac : ∑ w, (if T w then b w * ((∑ z, if S z then a z else 0) -
      ∑ z, if S z ∧ Φ z w₀ = ζ then a z else 0) else 0) =
      ((∑ z, if S z then a z else 0) - ∑ z, if S z ∧ Φ z w₀ = ζ then a z else 0) *
        ∑ w, if T w then b w else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  rw [hfac] at hlow
  have hdiv := (le_div_iff₀ hT).2 hlow
  linarith

/-- Enlarging an event can only increase its mass. -/
theorem sum_ite_le_of_imp {Z : Type} [Fintype Z] (a : Z → ℝ) (ha : ∀ z, 0 ≤ a z)
    {P Q : Z → Prop} [DecidablePred P] [DecidablePred Q] (hPQ : ∀ z, P z → Q z) :
    (∑ z, if P z then a z else 0) ≤ ∑ z, if Q z then a z else 0 := by
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hP : P z
  · simp [hP, hPQ z hP]
  · by_cases hQ : Q z
    · simp [hP, hQ, ha z]
    · simp [hP, hQ]

/-! ### Rectangles from fixed phases -/

/-- On a product of cosets with orthogonal directions the pairing is a row phase times a column
phase: `e(z, w) e(x, y) = e(z, y) e(x, w)`. -/
theorem phase_mul_phase {G D : Type} [AddCommGroup G] [AddCommGroup D] {e : G → D → ℂ}
    (he : perfect e) {H : AddSubgroup G} {K : AddSubgroup D}
    (horth : ∀ u ∈ H, ∀ v ∈ K, e u v = 1) {z x : G} {w y : D} (hz : z - x ∈ H)
    (hw : w - y ∈ K) : e z w * e x y = e z y * e x w := by
  have h := he.add_add x (z - x) y (w - y)
  have hrow := he.add_left x (z - x) y
  have hcol := he.add_right x y (w - y)
  rw [add_sub_cancel, add_sub_cancel, horth _ hz _ hw, mul_one] at h
  rw [add_sub_cancel] at hrow hcol
  rw [h, hrow, hcol]
  ring

/-- Fixing a row phase and a column phase on a product of cosets with orthogonal directions
gives a constant rectangle whose masses are at least the masses of the two fibres. -/
theorem rectangle_of_fibres {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G]
    [AddCommGroup D] {e : G → D → ℂ} (he : perfect e) (p : Law G) (r : Law D)
    {H : AddSubgroup G} {K : AddSubgroup D} (horth : ∀ u ∈ H, ∀ v ∈ K, e u v = 1)
    {x z₀ : G} {y w₀ : D} (hz₀ : z₀ - x ∈ H) (hw₀ : w₀ - y ∈ K) {c₁ c₂ : ℂ} {L : ℝ}
    (hA : (2 : ℝ) ^ (-L) ≤ ∑ z, if z - x ∈ H ∧ e z w₀ = c₁ then p.mass z else 0)
    (hB : (2 : ℝ) ^ (-L) ≤ ∑ w, if w - y ∈ K ∧ e z₀ w = c₂ then r.mass w else 0) :
    rectangle p r e L := by
  have hpos : (0 : ℝ) < 2 ^ (-L) := by positivity
  obtain ⟨x₁, hx₁⟩ : ∃ z, z - x ∈ H ∧ e z w₀ = c₁ := by
    by_contra hnone
    push Not at hnone
    have h0 : (∑ z, if z - x ∈ H ∧ e z w₀ = c₁ then p.mass z else 0) = 0 :=
      Finset.sum_eq_zero fun z _ => ite_eq_right_iff.2 fun hz => (hnone z hz.1 hz.2).elim
    linarith
  obtain ⟨y₁, hy₁⟩ : ∃ w, w - y ∈ K ∧ e z₀ w = c₂ := by
    by_contra hnone
    push Not at hnone
    have h0 : (∑ w, if w - y ∈ K ∧ e z₀ w = c₂ then r.mass w else 0) = 0 :=
      Finset.sum_eq_zero fun w _ => ite_eq_right_iff.2 fun hw => (hnone w hw.1 hw.2).elim
    linarith
  have hsplit : ∀ z w, z - x ∈ H → w - y ∈ K → e z w * e z₀ w₀ = e z w₀ * e z₀ w := by
    intro z w hz hw
    have hz' := H.sub_mem hz hz₀
    have hw' := K.sub_mem hw hw₀
    rw [sub_sub_sub_cancel_right] at hz' hw'
    exact phase_mul_phase he horth hz' hw'
  have hconst : ∀ z ∈ {z | z - x ∈ H ∧ e z w₀ = c₁}, ∀ w ∈ {w | w - y ∈ K ∧ e z₀ w = c₂},
      e z w = e x₁ y₁ := by
    intro z hz w hw
    rw [Set.mem_ofPred_eq] at hz hw
    have h1 := hsplit z w hz.1 hw.1
    have h2 := hsplit x₁ y₁ hx₁.1 hy₁.1
    rw [hz.2, hw.2] at h1
    rw [hx₁.2, hy₁.2] at h2
    exact mul_right_cancel₀ (he.ne_zero z₀ w₀) (h1.trans h2.symm)
  obtain ⟨H', K', hs, ht, hc, -⟩ := extend_constant he (s := {z | z - x ∈ H ∧ e z w₀ = c₁})
    (t := {w | w - y ∈ K ∧ e z₀ w = c₂}) hx₁ hy₁ hconst
  refine ⟨H', K', x₁, y₁, hA.trans ?_, hB.trans ?_, hc⟩
  · unfold cosetMass
    exact sum_ite_le_of_imp p.mass p.nonneg (P := fun z => z - x ∈ H ∧ e z w₀ = c₁)
      (Q := fun z => z - x₁ ∈ H') fun z hz => hs z hz
  · unfold cosetMass
    exact sum_ite_le_of_imp r.mass r.nonneg (P := fun w => w - y ∈ K ∧ e z₀ w = c₂)
      (Q := fun w => w - y₁ ∈ K') fun w hw => ht w hw

/-! ### Numerical estimates -/

/-- `1 - x ≤ 2^{-x}` for `x ≥ 0`. -/
theorem one_sub_le_two_rpow_neg {x : ℝ} (hx : 0 ≤ x) : 1 - x ≤ (2 : ℝ) ^ (-x) := by
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  rw [Real.rpow_def_of_pos two_pos]
  have h1 := Real.add_one_le_exp (Real.log 2 * -x)
  nlinarith [mul_le_mul_of_nonneg_right hlog hx]

/-- `2^{-x} (1 + x/2) ≤ 1` for `x ≥ 0`. -/
theorem two_rpow_neg_mul_le_one {x : ℝ} (hx : 0 ≤ x) : (2 : ℝ) ^ (-x) * (1 + x / 2) ≤ 1 := by
  have hlog : 1 / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (two_pos : (0 : ℝ) < 2)
    norm_num at this
    linarith
  have hexp : 1 + x / 2 ≤ (2 : ℝ) ^ x := by
    rw [Real.rpow_def_of_pos two_pos]
    have h1 := Real.add_one_le_exp (Real.log 2 * x)
    nlinarith [mul_le_mul_of_nonneg_right hlog hx]
  have hpos : 0 < (2 : ℝ) ^ (-x) := by positivity
  calc (2 : ℝ) ^ (-x) * (1 + x / 2) ≤ 2 ^ (-x) * 2 ^ x := mul_le_mul_of_nonneg_left hexp hpos.le
    _ = 1 := by rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]

/-- The loss of the fine case: `2^{-64 L} ≤ 1 - 2L - L²/16` for `0 ≤ L ≤ 1/4`. -/
theorem two_rpow_neg_le_fine {L : ℝ} (h0 : 0 ≤ L) (h1 : L ≤ 1 / 4) :
    (2 : ℝ) ^ (-(64 * L)) ≤ 1 - 2 * L - L ^ 2 / 16 := by
  have h := two_rpow_neg_mul_le_one (by positivity : 0 ≤ 64 * L)
  have key : 1 ≤ (1 - 2 * L - L ^ 2 / 16) * (1 + 64 * L / 2) := by
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]
  exact le_of_mul_le_mul_right (h.trans key) (by positivity)

/-- The loss of the coarse case: `2^{-q⁶ L} ≤ 2^{-2L} / q` for `q ≥ 2` and `L ≥ 1/4`. -/
theorem two_rpow_neg_coarse {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 / 4 ≤ L) :
    (2 : ℝ) ^ (-((q : ℝ) ^ 6 * L)) ≤ (2 : ℝ) ^ (-(2 * L)) / q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpow : (q : ℝ) ≤ 2 ^ (q : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.lt_two_pow_self.le
  have h16 : (16 : ℝ) ≤ (q : ℝ) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (q : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hq' 4
  have hqL : 0 ≤ (q : ℝ) ^ 2 * L := by positivity
  have hexp : 2 * L + q ≤ (q : ℝ) ^ 6 * L := by
    have h1 : 16 * ((q : ℝ) ^ 2 * L) ≤ (q : ℝ) ^ 4 * ((q : ℝ) ^ 2 * L) :=
      mul_le_mul_of_nonneg_right h16 hqL
    have h2 : (q : ℝ) ^ 6 * L = (q : ℝ) ^ 4 * ((q : ℝ) ^ 2 * L) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hq' (by positivity : (0 : ℝ) ≤ q * L)]
  calc (2 : ℝ) ^ (-((q : ℝ) ^ 6 * L)) ≤ 2 ^ (-(2 * L) + -(q : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = 2 ^ (-(2 * L)) * (2 ^ (q : ℝ))⁻¹ := by
        rw [Real.rpow_add two_pos, Real.rpow_neg two_pos.le (q : ℝ)]
    _ ≤ 2 ^ (-(2 * L)) * (q : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) (by positivity)
    _ = 2 ^ (-(2 * L)) / q := (div_eq_mul_inv _ _).symm

/-! ### Phase fixing -/

/-- Phase fixing for `0 < h < 1` (end of Section 5.2). Orthogonal pieces of joint mass
`2^{-2L}` with `L = q^C √(n h)` contain a constant rectangle of loss `q^{C+6} √(n h)`. -/
theorem fix_phases {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]
    {q : ℕ} (hq : 2 ≤ q) (kill : ∀ z : G, q • z = 0) {e : G → D → ℂ} (he : perfect e)
    (p : Law G) (r : Law D) {C h : ℝ} (hC : 5 ≤ C) (hh : 0 < h) (hh' : h < 1)
    (hn : 1 ≤ bits (Fintype.card G))
    (hb : (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * e x y‖)
    (ho : orthogonalPieces p r e ((q : ℝ) ^ C * Real.sqrt (bits (Fintype.card G) * h))) :
    rectangle p r e ((q : ℝ) ^ (C + 6) * Real.sqrt (bits (Fintype.card G) * h)) := by
  obtain ⟨H, K, x, y, hmass, horth⟩ := ho
  have hqpos : 0 < q := by omega
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hloss : (q : ℝ) ^ (C + 6) * Real.sqrt (bits (Fintype.card G) * h) =
      (q : ℝ) ^ 6 * ((q : ℝ) ^ C * Real.sqrt (bits (Fintype.card G) * h)) := by
    rw [Real.rpow_add hq0, show (q : ℝ) ^ (6 : ℝ) = (q : ℝ) ^ 6 by norm_num]
    ring
  rw [hloss]
  have hsq : Real.sqrt (bits (Fintype.card G) * h) ^ 2 = bits (Fintype.card G) * h :=
    Real.sq_sqrt (mul_nonneg (by linarith) hh.le)
  have hQ5 : (q : ℝ) ^ 5 ≤ (q : ℝ) ^ C := by
    have h5 := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ q) hC
    rwa [show (q : ℝ) ^ (5 : ℝ) = (q : ℝ) ^ 5 by norm_num] at h5
  have hL0 : 0 ≤ (q : ℝ) ^ C * Real.sqrt (bits (Fintype.card G) * h) := by positivity
  have hL2 : 256 * (q : ℝ) ^ 2 * h ≤
      ((q : ℝ) ^ C * Real.sqrt (bits (Fintype.card G) * h)) ^ 2 := by
    rw [mul_pow, hsq]
    have h8 : (256 : ℝ) ≤ (q : ℝ) ^ 8 := by
      calc (256 : ℝ) = 2 ^ 8 := by norm_num
        _ ≤ (q : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hq2 8
    have h10 : (q : ℝ) ^ 10 ≤ ((q : ℝ) ^ C) ^ 2 := by
      calc (q : ℝ) ^ 10 = ((q : ℝ) ^ 5) ^ 2 := by ring
        _ ≤ ((q : ℝ) ^ C) ^ 2 := pow_le_pow_left₀ (by positivity) hQ5 2
    have hnh : h ≤ bits (Fintype.card G) * h := le_mul_of_one_le_left hh.le hn
    have h256 : 256 * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 10 := by
      calc 256 * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 8 * (q : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = (q : ℝ) ^ 10 := by ring
    calc 256 * (q : ℝ) ^ 2 * h ≤ (q : ℝ) ^ 10 * h := mul_le_mul_of_nonneg_right h256 hh.le
      _ ≤ ((q : ℝ) ^ C) ^ 2 * h := mul_le_mul_of_nonneg_right h10 hh.le
      _ ≤ ((q : ℝ) ^ C) ^ 2 * (bits (Fintype.card G) * h) :=
          mul_le_mul_of_nonneg_left hnh (by positivity)
  generalize (q : ℝ) ^ C * Real.sqrt (bits (Fintype.card G) * h) = L at hmass hL0 hL2 ⊢
  have hPA0 := cosetMass_nonneg p H x
  have hPB0 := cosetMass_nonneg r K y
  have hA : (2 : ℝ) ^ (-(2 * L)) ≤ cosetMass p H x :=
    hmass.trans (mul_le_of_le_one_right hPA0 (cosetMass_le_one r K y))
  have hB : (2 : ℝ) ^ (-(2 * L)) ≤ cosetMass r K y :=
    hmass.trans (mul_le_of_le_one_left hPB0 (cosetMass_le_one p H x))
  have hroot := he.pow_eq_one kill
  by_cases hL4 : 1 / 4 ≤ L
  · -- Coarse case: a most likely value of each phase.
    have hx0 : x - x ∈ H := by
      rw [sub_self]
      exact H.zero_mem
    have hy0 : y - y ∈ K := by
      rw [sub_self]
      exact K.zero_mem
    obtain ⟨c₁, hc₁⟩ := exists_root_fibre hqpos p.mass p.nonneg (fun z => z - x ∈ H)
      (fun z => e z y) fun z => hroot z y
    obtain ⟨c₂, hc₂⟩ := exists_root_fibre hqpos r.mass r.nonneg (fun w => w - y ∈ K)
      (fun w => e x w) fun w => hroot x w
    have hcoarse := two_rpow_neg_coarse hq hL4
    refine rectangle_of_fibres he p r horth hx0 hy0 (c₁ := c₁) (c₂ := c₂) ?_ ?_
    · calc (2 : ℝ) ^ (-((q : ℝ) ^ 6 * L)) ≤ (2 : ℝ) ^ (-(2 * L)) / q := hcoarse
        _ ≤ cosetMass p H x / q := div_le_div_of_nonneg_right hA hq0.le
        _ ≤ _ := hc₁
    · calc (2 : ℝ) ^ (-((q : ℝ) ^ 6 * L)) ≤ (2 : ℝ) ^ (-(2 * L)) / q := hcoarse
        _ ≤ cosetMass r K y / q := div_le_div_of_nonneg_right hB hq0.le
        _ ≤ _ := hc₂
  · -- Fine case: one value of the pairing carries almost all of the mass.
    push Not at hL4
    have h2L := one_sub_le_two_rpow_neg (by linarith : 0 ≤ 2 * L)
    have hPAh : 1 / 2 ≤ cosetMass p H x := by linarith
    have hPBh : 1 / 2 ≤ cosetMass r K y := by linarith
    have hω1 : ∑ zw : G × D, p.mass zw.1 * r.mass zw.2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, r.total, mul_one, p.total]
    obtain ⟨ζ, hζ⟩ := exists_concentrated_value (I := G × D) hqpos
      (fun zw => p.mass zw.1 * r.mass zw.2) (fun zw => mul_nonneg (p.nonneg _) (r.nonneg _))
      hω1 (fun zw => e zw.1 zw.2) (fun zw => he.norm_eq _ _) (fun zw => hroot _ _)
    have hζ' : ∑ z, ∑ w, p.mass z * r.mass w * (if e z w = ζ then 0 else 1) ≤
        4 * q ^ 2 * (1 - ‖∑ z, ∑ w, (p.mass z : ℂ) * r.mass w * e z w‖ ^ 2) := by
      simpa only [Fintype.sum_prod_type, Complex.ofReal_mul] using hζ
    have hbias : 1 - ‖∑ z, ∑ w, (p.mass z : ℂ) * r.mass w * e z w‖ ^ 2 ≤ 2 * h := by
      have h1 := one_sub_le_two_rpow_neg hh.le
      have h2 : (1 - h) ^ 2 ≤ ‖∑ z, ∑ w, (p.mass z : ℂ) * r.mass w * e z w‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith) (h1.trans hb) 2
      nlinarith
    have hoff : ∑ z, ∑ w, p.mass z * r.mass w * (if e z w = ζ then 0 else 1) ≤
        8 * q ^ 2 * h := by
      calc _ ≤ _ := hζ'
        _ ≤ 4 * q ^ 2 * (2 * h) := mul_le_mul_of_nonneg_left hbias (by positivity)
        _ = 8 * q ^ 2 * h := by ring
    have hoffB : ∑ w, ∑ z, r.mass w * p.mass z * (if e z w = ζ then 0 else 1) ≤
        8 * q ^ 2 * h := by
      refine le_trans (le_of_eq ?_) hoff
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hPApos : 0 < cosetMass p H x := by linarith
    have hPBpos : 0 < cosetMass r K y := by linarith
    obtain ⟨w₀, hw₀, hfA⟩ := exists_fine_fibre p.mass r.mass p.nonneg r.nonneg
      (fun z => z - x ∈ H) (fun w => w - y ∈ K) e ζ hoff hPBpos
    obtain ⟨z₀, hz₀, hfB⟩ := exists_fine_fibre r.mass p.mass r.nonneg p.nonneg
      (fun w => w - y ∈ K) (fun z => z - x ∈ H) (fun w z => e z w) ζ hoffB hPApos
    have hε0 : (0 : ℝ) ≤ 8 * q ^ 2 * h := by positivity
    have hfine := two_rpow_neg_le_fine hL0 hL4.le
    have h64 : (2 : ℝ) ^ (-((q : ℝ) ^ 6 * L)) ≤ 2 ^ (-(64 * L)) := by
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      have h6 : (64 : ℝ) ≤ (q : ℝ) ^ 6 := by
        calc (64 : ℝ) = 2 ^ 6 := by norm_num
          _ ≤ (q : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hq2 6
      nlinarith
    have hdivA : 8 * q ^ 2 * h / cosetMass r K y ≤ L ^ 2 / 16 := by
      calc 8 * q ^ 2 * h / cosetMass r K y ≤ 8 * q ^ 2 * h / (1 / 2) :=
            div_le_div_of_nonneg_left hε0 (by norm_num) hPBh
        _ = 16 * q ^ 2 * h := by ring
        _ ≤ L ^ 2 / 16 := by linarith
    have hdivB : 8 * q ^ 2 * h / cosetMass p H x ≤ L ^ 2 / 16 := by
      calc 8 * q ^ 2 * h / cosetMass p H x ≤ 8 * q ^ 2 * h / (1 / 2) :=
            div_le_div_of_nonneg_left hε0 (by norm_num) hPAh
        _ = 16 * q ^ 2 * h := by ring
        _ ≤ L ^ 2 / 16 := by linarith
    refine rectangle_of_fibres he p r horth hz₀ hw₀ (c₁ := ζ) (c₂ := ζ) ?_ ?_
    · calc (2 : ℝ) ^ (-((q : ℝ) ^ 6 * L)) ≤ 1 - 2 * L - L ^ 2 / 16 := h64.trans hfine
        _ ≤ cosetMass p H x - 8 * q ^ 2 * h / cosetMass r K y := by linarith
        _ ≤ _ := hfA
    · calc (2 : ℝ) ^ (-((q : ℝ) ^ 6 * L)) ≤ 1 - 2 * L - L ^ 2 / 16 := h64.trans hfine
        _ ≤ cosetMass r K y - 8 * q ^ 2 * h / cosetMass p H x := by linarith
        _ ≤ _ := hfB

end ApproximateDuality
