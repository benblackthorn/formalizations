module

public import ConductorDescent.Statements.Pairs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import ConductorDescent.Boundary.Roots
import Mathlib.Analysis.MeanInequalities
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Counting nonzero cyclotomic integers

Suppose a family of integral sums of roots has total squared modulus an integer
`n`. Every embedding preserves that total. More than `n` nonzero members
would have product of modulus less than one in every embedding by AM–GM.
Kronecker's theorem excludes such a nonzero integral product.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset NumberField.Embeddings

variable {k : ℕ}

/-- Lift a signed sum and its conjugate to the same field. Each embedding
sends the second element to the conjugate of the image of the first. -/
theorem lift_sum {K : Type*} [Field K] [NeZero k] (f : K →+* ℂ)
    {ζ : K} (hr : IsPrimitiveRoot ζ k) {z : ℂ} (hz : z ∈ AddSubgroup.closure (roots k)) :
    ∃ x y : K, f x = z ∧ IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, φ y = star (φ x) := by
  induction hz using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨j, _, hj⟩ := (hr.map_of_injective f.injective).eq_pow_of_pow_eq_one ha
    refine ⟨ζ ^ j, (ζ ^ j)⁻¹, by simpa using hj, (hr.isIntegral (NeZero.pos k)).pow j, ?_⟩
    intro φ
    rw [map_inv₀, map_pow]
    exact (star_eq_inv (NeZero.ne k)
      (letter_pow (hr.map_of_injective φ.injective).pow_eq_one)).symm
  | zero => exact ⟨0, 0, map_zero f, isIntegral_zero, fun φ => by simp⟩
  | add a b _ _ ia ib =>
    obtain ⟨x, y, hx, hi, hy⟩ := ia
    obtain ⟨u, v, hu, hj, hv⟩ := ib
    exact ⟨x + u, y + v, by rw [map_add, hx, hu], hi.add hj,
      fun φ => by rw [map_add, map_add, hy, hv, star_add]⟩
  | neg a _ ia =>
    obtain ⟨x, y, hx, hi, hy⟩ := ia
    exact ⟨-x, -y, by rw [map_neg, hx], hi.neg, fun φ => by rw [map_neg, map_neg, hy, star_neg]⟩

variable {I : Type*}

private theorem product_lt_one (s : Finset I) (v : I → ℂ)
    (small : (∑ i ∈ s, ‖v i‖ ^ 2) < s.card) : ‖∏ i ∈ s, v i‖ < 1 := by
  have pos : 0 < (s.card : ℝ) := lt_of_le_of_lt (sum_nonneg fun _ _ => sq_nonneg _) small
  have gm := Real.geom_mean_le_arith_mean s (fun _ => 1) (fun i => ‖v i‖ ^ 2)
    (fun _ _ => zero_le_one) (by simpa using pos) (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one, one_mul, prod_pow,
    ← norm_prod] at gm
  by_contra! large
  have lower := Real.one_le_rpow (one_le_pow₀ large (n := 2)) (inv_nonneg.mpr pos.le)
  exact (not_lt_of_ge (lower.trans gm)) ((div_lt_one pos).mpr small)

/-- A natural total of squared moduli bounds the number of nonzero terms. -/
theorem support_bound [Fintype I] (hk : 0 < k) (z : I → ℂ)
    (hz : ∀ i, z i ∈ AddSubgroup.closure (roots k)) {n : ℕ}
    (total : ∑ i, z i * star (z i) = (n : ℂ)) :
    (univ.filter fun i => z i ≠ 0).card ≤ n := by
  let : NeZero k := ⟨hk.ne'⟩
  let K := CyclotomicField k ℚ
  have : IsCyclotomicExtension {k} ℚ K := by convert! CyclotomicField.isCyclotomicExtension k ℚ
  let f : K →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  have hr := IsCyclotomicExtension.zeta_spec k ℚ K
  choose x y hx hi hy using fun i => lift_sum f hr (hz i)
  let s := univ.filter fun i => z i ≠ 0
  have sum : (∑ i ∈ s, x i * y i) = (n : K) := by
    apply f.injective
    simp only [map_sum, map_mul, map_natCast, hy, hx]
    rw [show (∑ i ∈ s, z i * star (z i)) = ∑ i, z i * star (z i) from
      sum_filter_of_ne (fun _ _ h => left_ne_zero_of_mul h)]
    exact total
  have nz : ∏ i ∈ s, x i ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i h e => (mem_filter.mp h).2 ?_
    rw [← hx, e, map_zero]
  by_contra! many
  have small (φ : K →+* ℂ) : ‖φ (∏ i ∈ s, x i)‖ < 1 := by
    have eq : ∑ i ∈ s, ‖φ (x i)‖ ^ 2 = (n : ℝ) := by
      have h := congrArg φ sum
      apply Complex.ofReal_injective
      simpa only [map_sum, map_mul, map_natCast, hy, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_sum, Complex.ofReal_natCast] using h
    rw [map_prod]
    apply product_lt_one
    rw [eq]
    exact_mod_cast many
  obtain ⟨m, hm, hp⟩ := pow_eq_one_of_norm_le_one K ℂ nz
    (IsIntegral.prod x (fun i _ => hi i)) (fun φ => (small φ).le)
  exact (small f).ne (Complex.norm_eq_one_of_pow_eq_one
    (by rw [← map_pow, hp, map_one]) hm.ne')

/-- With an odd alphabet, an integral sum of squared modulus one is a letter
or the negative of a letter. Conjugation commutes with every embedding here. -/
theorem signed_root (ho : Odd k) {z : ℂ} (hz : z ∈ AddSubgroup.closure (roots k))
    (unit : z * star z = 1) : z ∈ roots k ∨ -z ∈ roots k := by
  let : NeZero k := ⟨ho.pos.ne'⟩
  let K := CyclotomicField k ℚ
  have : IsCyclotomicExtension {k} ℚ K := by convert! CyclotomicField.isCyclotomicExtension k ℚ
  let f : K →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  let ζ := IsCyclotomicExtension.zeta k ℚ K
  have hr : IsPrimitiveRoot ζ k := IsCyclotomicExtension.zeta_spec k ℚ K
  obtain ⟨x, y, hx, hi, hy⟩ := lift_sum f hr hz
  have prod : x * y = 1 := by
    apply f.injective
    rw [map_mul, map_one, hy, hx, unit]
  have norm (φ : K →+* ℂ) : ‖φ x‖ = 1 := by
    have h := congrArg φ prod
    rw [map_mul, map_one, hy, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_eq_one] at h
    exact (sq_eq_one_iff.mp h).resolve_right (by linarith only [norm_nonneg (φ x)])
  obtain ⟨n, pos, eq⟩ := pow_eq_one_of_norm_eq_one K ℂ hi norm
  obtain ⟨j, _, e⟩ := hr.exists_pow_or_neg_mul_pow_of_isOfFinOrder ho
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, pos, eq⟩)
  have letter : f (ζ ^ j) ∈ roots k := by
    rw [map_pow]
    exact letter_pow (hr.map_of_injective f.injective).pow_eq_one
  rcases e with h | h
  · exact .inl (by rw [← hx, h]; exact letter)
  exact .inr (by rw [← hx, h, map_neg, neg_neg]; exact letter)

end ConductorDescent.SmallNorm
