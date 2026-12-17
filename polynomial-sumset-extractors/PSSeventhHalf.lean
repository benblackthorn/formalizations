module

public import PolynomialSums
import Mathlib.FieldTheory.Finite.GaloisField

/-! Take the subfield of half the binary dimension. On a suitable line over this
subfield, every seventh power lies in the kernel of the chosen binary linear form. -/

public section
namespace PolynomialSums.Seventh

/-- Inverting seven modulo 2^m + 1 only requires three cases. -/
private theorem line_exponent (m : ℕ) : ∃ j r : ℕ, 7 * r = 1 + (2 ^ m + 1) * j := by
  have h : 2 ^ m % 7 = 1 ∨ 2 ^ m % 7 = 2 ∨ 2 ^ m % 7 = 4 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h | h <;> simp [h]
  rcases h with h | h | h
  · exact ⟨3, (1 + (2 ^ m + 1) * 3) / 7, by omega⟩
  · exact ⟨2, (1 + (2 ^ m + 1) * 2) / 7, by omega⟩
  · exact ⟨4, (1 + (2 ^ m + 1) * 4) / 7, by omega⟩

/-- Every nonzero scalar times the subfield contains a nonzero seventh power. -/
private theorem scale_line {m : ℕ} (hm : 0 < m)
    {K : Type} [Field K] [Algebra F K] [Finite K]
    (e : V (2 * m) ≃ₗ[F] K) (i : GaloisField 2 m →ₐ[F] K)
    (b : K) (hb : b ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ ∃ t : GaloisField 2 m, a ^ 7 = b * i t := by
  let : Algebra (GaloisField 2 m) K := i.toRingHom.toAlgebra
  have hK : Nat.card K = 2 ^ m * 2 ^ m := by
    rw [← Nat.card_congr e.toEquiv, V, Nat.card_fun, Nat.card_fin, F,
      Nat.card_eq_fintype_card, ZMod.card, two_mul, pow_add]
  have hq : 1 < (2 : ℕ) ^ m := one_lt_pow₀ (by decide) hm.ne'
  have hdiv : (Nat.card K - 1) / (Nat.card (GaloisField 2 m) - 1) = 2 ^ m + 1 := by
    rw [hK, GaloisField.card 2 m hm.ne']
    apply Nat.div_eq_of_eq_mul_right (by omega)
    rw [Nat.sub_mul, one_mul, mul_add, mul_one]
    omega
  have norm : i (Algebra.norm (GaloisField 2 m) b) = b ^ (2 ^ m + 1) := by
    rw [← hdiv]
    exact FiniteField.algebraMap_norm_eq_pow
  obtain ⟨j, r, hr⟩ := line_exponent m
  refine ⟨b ^ r, pow_ne_zero _ hb, (Algebra.norm (GaloisField 2 m) b) ^ j, ?_⟩
  rw [← pow_mul, Nat.mul_comm r 7, hr, pow_add, pow_one, pow_mul, map_pow, norm]

/-- An entire line over the subfield is sent to zero by the chosen component.
The assertion also works for the zero linear form. -/
theorem half_dimension (m : ℕ) (hm : 0 < m) (K : Type) [Field K] [Algebra F K]
    (e : V (2 * m) ≃ₗ[F] K) (T : K →ₗ[F] F) :
    ∃ A : Submodule F (V (2 * m)), Module.finrank F A = m ∧
      ∀ x ∈ A, ∀ y ∈ A, T ((e (x + y)) ^ 7) = 0 := by
  have hK : Module.finrank F K = 2 * m := by
    rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have : Finite K := Finite.of_equiv _ e.toEquiv
  have hE := GaloisField.finrank 2 hm.ne'
  obtain ⟨i⟩ : Nonempty (GaloisField 2 m →ₐ[F] K) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by rw [hE, hK]; exact dvd_mul_left _ _)
  let M := ((LinearMap.mul F K).compr₂ T).compl₂ i.toLinearMap
  have hM : ¬Function.Injective M := by
    intro h
    have le := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_linearMap_self, hK, hE] at le
    omega
  obtain ⟨b, hb⟩ := not_forall.mp (mt (injective_iff_map_eq_zero M).mpr hM)
  obtain ⟨hb0, hbne⟩ := not_imp.mp hb
  obtain ⟨a, ha, t, ht⟩ := scale_line hm e i b hbne
  let j := e.symm.toLinearMap.comp ((LinearMap.mulLeft F a).comp i.toLinearMap)
  have hj : Function.Injective j := by
    intro x y hxy
    exact i.injective (mul_left_cancel₀ ha (e.symm.injective hxy))
  refine ⟨j.range, (LinearMap.finrank_range_of_inj hj).trans hE, ?_⟩
  intro x hx y hy
  obtain ⟨z, hz⟩ := j.range.add_mem hx hy
  rw [← hz]
  change T ((e (e.symm (a * i z))) ^ 7) = 0
  rw [e.apply_symm_apply, mul_pow, ht, mul_assoc, ← map_pow, ← map_mul]
  exact LinearMap.congr_fun hb0 (t * z ^ 7)

end PolynomialSums.Seventh
