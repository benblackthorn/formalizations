module

public import ConductorDescent.Boundary.Roots
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# The two nonzero sums are roots of unity

Write each conjugated entry as an inverse. Every embedding of the cyclotomic field
then preserves the lag equations. At each embedding the squared norms of the two
row sums add to two. Apply Kronecker first to the product and then to each sum.
-/

public section

namespace ConductorDescent.Boundary

universe u v

open NumberField.Embeddings

private theorem torsion_of_pooled_energy {K : Type u} [Field K] [NumberField K]
    (x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hi : IsIntegral ℤ x) (hj : IsIntegral ℤ y)
    (he : ∀ φ : K →+* ℂ, ‖φ x‖ ^ 2 + ‖φ y‖ ^ 2 = 2) :
    IsOfFinOrder x ∧ IsOfFinOrder y := by
  obtain ⟨n, hn, hpow⟩ := pow_eq_one_of_norm_le_one K ℂ
    (mul_ne_zero hx hy) (hi.mul hj) (fun φ => by
      rw [map_mul, norm_mul]
      nlinarith only [he φ, sq_nonneg (‖φ x‖ - ‖φ y‖)])
  have hab (φ : K →+* ℂ) : ‖φ x‖ = 1 ∧ ‖φ y‖ = 1 := by
    have hp := Complex.norm_eq_one_of_pow_eq_one
      (show (φ (x * y)) ^ n = 1 by rw [← map_pow, hpow, map_one]) hn.ne'
    rw [map_mul, norm_mul] at hp
    have heq : ‖φ x‖ = ‖φ y‖ := by nlinarith only [he φ, hp, sq_nonneg (‖φ x‖ - ‖φ y‖)]
    rw [← heq] at hp
    have hxone : ‖φ x‖ = 1 := by nlinarith only [hp, norm_nonneg (φ x)]
    exact ⟨hxone, heq.symm.trans hxone⟩
  obtain ⟨a, ha, hxpow⟩ := pow_eq_one_of_norm_eq_one K ℂ hi (fun φ => (hab φ).1)
  obtain ⟨b, hb, hypow⟩ := pow_eq_one_of_norm_eq_one K ℂ hj (fun φ => (hab φ).2)
  exact ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨a, ha, hxpow⟩,
    isOfFinOrder_iff_pow_eq_one.mpr ⟨b, hb, hypow⟩⟩

private theorem doubled_of_odd_cyclotomic {K : Type u} [Field K] [NumberField K]
    {k : ℕ} [NeZero k] [IsCyclotomicExtension {k} ℚ K]
    (hk : Odd k) {ζ x : K} (hr : IsPrimitiveRoot ζ k) (ht : IsOfFinOrder x) : x ^ (2 * k) = 1 := by
  obtain ⟨r, _, he⟩ := hr.exists_pow_or_neg_mul_pow_of_isOfFinOrder hk ht
  have hzz : (ζ ^ r) ^ k = 1 := by rw [pow_right_comm, hr.pow_eq_one, one_pow]
  rcases he with he | he
  · rw [he, Nat.mul_comm 2 k, pow_mul, hzz, one_pow]
  · rw [he, Nat.mul_comm 2 k, pow_mul, hk.neg_pow, hzz]
    norm_num

variable {G : Type u} [Group G] [Fintype G]

private theorem sum_autocorrelation (A : G → ℂ) :
    (∑ s : G, autocorrelation A s) = rowSum A * star (rowSum A) := by
  unfold autocorrelation rowSum
  rw [Finset.sum_comm, star_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft i) (fun j : G => star (A j))

private theorem autocorrelation_one {k : ℕ} (hk : k ≠ 0) (A : G → ℂ) (hA : IsRow k A) :
    autocorrelation A 1 = Fintype.card G := by
  have he (i : G) : A i ≠ 0 := letter_ne_zero hk (hA i)
  simp [autocorrelation, star_eq_inv hk (hA _), he]

private theorem pooled_energy {k : ℕ} (hk : k ≠ 0) (A B : G → ℂ)
    (hA : IsRow k A) (hB : IsRow k B) (h : LagEquations A B) :
    ‖rowSum A‖ ^ 2 + ‖rowSum B‖ ^ 2 = 2 := by
  classical
  have he (s : G) : autocorrelation A s + autocorrelation B s =
      (if s = 1 then 2 * ((Fintype.card G : ℂ) + 1) else 0) - 2 := by
    by_cases hs : s = 1
    · subst s
      simp only [ite_true, autocorrelation_one hk _ hA, autocorrelation_one hk _ hB]
      ring
    · simpa [hs] using h s hs
  have ht : rowSum A * star (rowSum A) + rowSum B * star (rowSum B) = 2 := by
    rw [← sum_autocorrelation, ← sum_autocorrelation, ← Finset.sum_add_distrib]
    simp_rw [he]
    simp [Finset.sum_sub_distrib]
    ring
  apply_fun Complex.re at ht
  simpa [Complex.star_def, Complex.mul_conj, Complex.sq_norm] using ht

/-- Cancellation at a single lag. The entries can be arbitrary complex numbers. -/
theorem autocorrelation_phase {k : ℕ} (hk : k ≠ 0) (a : ℂ) (ha : IsLetter k a)
    (A : G → ℂ) (s : G) :
    autocorrelation (phase a A) s = autocorrelation A s := by
  have nz := letter_ne_zero hk ha
  have unit : a * star a = 1 := by rw [star_eq_inv hk ha, mul_inv_cancel₀ nz]
  unfold autocorrelation
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change (a * A i) * star (a * A (i * s)) = A i * star (A (i * s))
  rw [star_mul', mul_mul_mul_comm, unit, one_mul]

/-- The off-identity equations survive the two independent phase choices. -/
theorem phase_lags {k : ℕ} (hk : k ≠ 0) {a b : ℂ}
    (ha : IsLetter k a) (hb : IsLetter k b) {A B : G → ℂ} (h : LagEquations A B) :
    LagEquations (phase a A) (phase b B) := by
  intro s hs
  rw [autocorrelation_phase hk _ ha, autocorrelation_phase hk _ hb]
  exact h s hs

/-- Writing conjugation as inversion makes the expression compatible with embeddings. -/
private def quotientLag {K : Type v} [Field K] (R : G → K) (s : G) : K :=
  ∑ i, R i / R (i * s)

omit [Group G] [Fintype G] in
private theorem map_row {K : Type v} [Field K] {k : ℕ} (f : K →+* ℂ)
    {R : G → K} (hm : ∀ i, (R i) ^ k = 1) : IsRow k (fun i => f (R i)) := by
  intro i
  change f (R i) ^ k = 1
  rw [← map_pow, hm, map_one]

private theorem map_quotientLag {K : Type v} [Field K] {k : ℕ} (hk : k ≠ 0)
    (f : K →+* ℂ) (R : G → K) (hm : ∀ i, (R i) ^ k = 1) (s : G) :
    f (quotientLag R s) = autocorrelation (fun i => f (R i)) s := by
  simp only [quotientLag, autocorrelation, map_sum, div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_eq_inv hk (map_row f hm (i * s)), map_mul, map_inv₀]

/-- The energy identity transfers from one embedding of the letter field to every other.
Writing the conjugate as an inverse also works for nonreal embeddings. -/
theorem energy_embeddings {K : Type v} [Field K] {k : ℕ} (hk : 0 < k)
    (U V : G → K) (hU : ∀ i, U i ^ k = 1) (hV : ∀ i, V i ^ k = 1)
    (f : K →+* ℂ) (pair : LagEquations (fun i => f (U i)) (fun i => f (V i))) :
    ∀ φ : K →+* ℂ, ‖φ (∑ i, U i)‖ ^ 2 + ‖φ (∑ i, V i)‖ ^ 2 = 2 := by
  have hh (s : G) (hs : s ≠ 1) : quotientLag U s + quotientLag V s = -2 := by
    apply f.injective
    rw [map_add, map_quotientLag hk.ne' f U hU, map_quotientLag hk.ne' f V hV]
    simpa [show f 2 = 2 from map_ofNat f 2] using pair s hs
  have hf (φ : K →+* ℂ) : LagEquations (fun i => φ (U i)) (fun i => φ (V i)) := by
    intro s hs
    rw [← map_quotientLag hk.ne' φ U hU, ← map_quotientLag hk.ne' φ V hV, ← map_add, hh s hs]
    simp [map_ofNat]
  intro φ
  simpa [rowSum] using pooled_energy hk.ne' _ _ (map_row φ hU) (map_row φ hV) (hf φ)

/-- When the two sums are nonzero, each belongs to the doubled alphabet `μ_(2k)`. -/
theorem rowSum_pow {k : ℕ} (hk : 0 < k) (ho : Odd k)
    (A B : G → ℂ) (hA : IsRow k A) (hB : IsRow k B) (pair : LagEquations A B)
    (nA : rowSum A ≠ 0) (nB : rowSum B ≠ 0) :
    (rowSum A) ^ (2 * k) = 1 ∧ (rowSum B) ^ (2 * k) = 1 := by
  let : NeZero k := ⟨hk.ne'⟩
  let K := CyclotomicField k ℚ
  have : IsCyclotomicExtension {k} ℚ K := by convert! CyclotomicField.isCyclotomicExtension k ℚ
  let f : K →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  let ζ : K := IsCyclotomicExtension.zeta k ℚ K
  have hr : IsPrimitiveRoot ζ k := IsCyclotomicExtension.zeta_spec k ℚ K
  have hfζ := hr.map_of_injective f.injective
  choose a _ ea using fun i => hfζ.eq_pow_of_pow_eq_one (hA i)
  choose b _ eb using fun i => hfζ.eq_pow_of_pow_eq_one (hB i)
  let U i := ζ ^ a i
  let V i := ζ ^ b i
  have hu (i : G) : f (U i) = A i := by simpa [U] using ea i
  have hv (i : G) : f (V i) = B i := by simpa [V] using eb i
  have hrp (r : ℕ) : (ζ ^ r) ^ k = 1 := by rw [pow_right_comm, hr.pow_eq_one, one_pow]
  have hU (i : G) : (U i) ^ k = 1 := hrp _
  have hV (i : G) : (V i) ^ k = 1 := hrp _
  have htU : f (∑ i, U i) = rowSum A := by simp only [map_sum, hu, rowSum]
  have htV : f (∑ i, V i) = rowSum B := by simp only [map_sum, hv, rowSum]
  have nzU : (∑ i, U i) ≠ 0 := fun hu₀ => nA (by rw [← htU, hu₀, map_zero])
  have nzV : (∑ i, V i) ≠ 0 := fun hv₀ => nB (by rw [← htV, hv₀, map_zero])
  have he := energy_embeddings hk U V hU hV f (by simpa only [hu, hv] using pair)
  have hi := hr.isIntegral hk
  obtain ⟨tx, ty⟩ := torsion_of_pooled_energy _ _ nzU nzV
    (IsIntegral.sum U fun i _ => hi.pow (a i)) (IsIntegral.sum V fun i _ => hi.pow (b i)) he
  have hdk {x : K} (t : IsOfFinOrder x) : x ^ (2 * k) = 1 :=
    doubled_of_odd_cyclotomic ho hr t
  exact ⟨by rw [← htU, ← map_pow, hdk tx, map_one], by rw [← htV, ← map_pow, hdk ty, map_one]⟩

end ConductorDescent.Boundary
