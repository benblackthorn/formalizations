module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.RootsOfUnity.Complex
import ConductorDescent.Boundary.Roots
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Tracing a root over all unit powers

For a letter of exact order `d ∣ k`, the normalized trace is `μ(d) / φ(d)`.
Compute it by summing primitive roots, then use the constant fibre size of
the reduction of units modulo `d`. A positive trace away from one requires
two distinct prime factors. This gives a stronger upper bound than the bound
on the absolute value.
-/

public section

namespace ConductorDescent.Boundary

open Finset Polynomial
open ArithmeticFunction (moebius)

private theorem all_roots_sum {n : ℕ} (hn : 0 < n) :
    (∑ z ∈ nthRootsFinset n (1 : ℂ), z) = if n = 1 then 1 else 0 := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let η := root n
  have hη : IsPrimitiveRoot η n := root_primitive n hn.ne'
  have he : (∑ i ∈ range n, η ^ i) = ∑ z ∈ nthRootsFinset n (1 : ℂ), z := by
    refine sum_bij (fun i _ => η ^ i) (fun i _ => ?_) (fun i hi j hj e => ?_)
      (fun z hz => ?_) (fun _ _ => rfl)
    · exact (mem_nthRootsFinset hn 1).mpr (letter_pow hη.pow_eq_one)
    · exact hη.pow_inj (mem_range.mp hi) (mem_range.mp hj) e
    · obtain ⟨i, hi, he⟩ := hη.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hz)
      exact ⟨i, mem_range.mpr hi, he⟩
  rw [← he]
  by_cases h : n = 1
  · simp [h]
  · rw [ite_eq_right h, hη.geom_sum_eq_zero (by omega)]

/-- The primitive-root sums and the Möbius function have identical divisor sums. -/
private theorem sum_primitive_roots {n : ℕ} (hn : 0 < n) :
    (∑ z ∈ primitiveRoots n ℂ, z) = (moebius n : ℂ) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hz : (∑ d ∈ n.divisors, ∑ z ∈ primitiveRoots d ℂ, z) = if n = 1 then 1 else 0 := by
      rw [← all_roots_sum hn, IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
      exact (sum_biUnion (fun _ _ _ _ h => IsPrimitiveRoot.disjoint h)).symm
    have hμ : (∑ d ∈ n.divisors, (moebius d : ℂ)) = if n = 1 then 1 else 0 := by
      rw [← ArithmeticFunction.one_apply]
      have h := congrArg (fun g : ArithmeticFunction ℂ => g n)
        (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
      simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply] using h
    have hm := Nat.mem_divisors_self n hn.ne'
    rw [← sum_erase_add _ _ hm] at hz hμ
    have he : (∑ d ∈ n.divisors.erase n, ∑ z ∈ primitiveRoots d ℂ, z) =
        ∑ d ∈ n.divisors.erase n, (moebius d : ℂ) := by
      apply sum_congr rfl
      intro d hd
      obtain ⟨hne, hd⟩ := mem_erase.mp hd
      have hdvd := (Nat.mem_divisors.mp hd).1
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd hn hdvd) hne) (Nat.pos_of_dvd_of_pos hdvd hn)
    rw [he] at hz
    exact add_left_cancel (hz.trans hμ.symm)

/-- Exponentiation by the representative of a unit modulo `k`. -/
@[expose]
noncomputable def rootUnitPower {k : ℕ} (z : ℂ) (u : (ZMod k)ˣ) : ℂ :=
  z ^ (u : ZMod k).val

/-- For `z ∈ μₖ`, the mean of the conjugates of `z` in the `k`th cyclotomic field. -/
@[expose]
noncomputable def rootUnitMean (k : ℕ) [NeZero k] (z : ℂ) : ℂ :=
  (∑ u : (ZMod k)ˣ, rootUnitPower z u) / (Nat.totient k : ℂ)

private noncomputable def unitsToPrimitives {d : ℕ} [NeZero d] {z : ℂ}
    (hz : IsPrimitiveRoot z d) : (ZMod d)ˣ ≃ primitiveRoots d ℂ := by
  classical
  refine Equiv.ofBijective (fun u => ⟨rootUnitPower z u,
    (mem_primitiveRoots (NeZero.pos d)).mpr (hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime u))⟩)
    ⟨?_, ?_⟩
  · intro u v e
    apply Units.ext
    rw [← ZMod.natCast_zmod_val (u : ZMod d), ← ZMod.natCast_zmod_val (v : ZMod d)]
    exact congrArg (fun i : ℕ => (i : ZMod d)) <|
      hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (congrArg Subtype.val e)
  · intro x
    have hx := (mem_primitiveRoots (NeZero.pos d)).mp x.property
    obtain ⟨i, hi, hc, he⟩ := hz.isPrimitiveRoot_iff.mp hx
    refine ⟨ZMod.unitOfCoprime i hc, Subtype.ext ?_⟩
    simpa only [rootUnitPower, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hi] using he

private theorem sum_exact_unit_powers {d : ℕ} [NeZero d] {z : ℂ}
    (hz : IsPrimitiveRoot z d) :
    (∑ u : (ZMod d)ˣ, rootUnitPower z u) = (moebius d : ℂ) := by
  classical
  have hs := Equiv.sum_comp (unitsToPrimitives hz) (fun a : primitiveRoots d ℂ => (a : ℂ))
  change (∑ u : (ZMod d)ˣ, rootUnitPower z u) = (∑ a : primitiveRoots d ℂ, (a : ℂ)) at hs
  exact hs.trans ((Finset.sum_coe_sort (primitiveRoots d ℂ) (fun x : ℂ => x)).trans
    (sum_primitive_roots (NeZero.pos d)))

private theorem pow_eq_reduced {k d : ℕ} [NeZero k] (h : d ∣ k) {z : ℂ}
    (hz : z ^ d = 1) (u : (ZMod k)ˣ) : rootUnitPower z u = rootUnitPower z (ZMod.unitsMap h u) := by
  have he : ((ZMod.unitsMap h u : (ZMod d)ˣ) : ZMod d) = ((u : ZMod k).val : ZMod d) := by
    rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
  rw [rootUnitPower, rootUnitPower, he, ZMod.val_natCast]
  exact (pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hz).symm

/-- A section identifies each fibre with a translate of the kernel. -/
private noncomputable def uniformEquiv {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) : A ≃ B × f.ker := by
  let choose (b : B) := Classical.choose (hf b)
  have h (b : B) : f (choose b) = b := Classical.choose_spec (hf b)
  refine {
    toFun := fun a => (f a, ⟨(choose (f a))⁻¹ * a, MonoidHom.mem_ker.mpr (by simp [h])⟩)
    invFun := fun b => choose b.1 * b.2
    left_inv := fun a => by simp
    right_inv := fun b => ?_ }
  rcases b with ⟨b, c⟩
  have hc : f (c : A) = 1 := MonoidHom.mem_ker.mp c.property
  simp only [map_mul, h, hc, mul_one, inv_mul_cancel_left]

private theorem mean_of_surj {A B : Type*} [Group A] [Group B] [Fintype A] [Fintype B]
    (f : A →* B) (hf : Function.Surjective f) (v : B → ℂ) :
    (∑ a, v (f a)) / (Fintype.card A : ℂ) = (∑ b, v b) / (Fintype.card B : ℂ) := by
  classical
  let e := uniformEquiv f hf
  have hsum := Equiv.sum_comp e (fun bc : B × f.ker => v bc.1)
  change (∑ a, v (f a)) = (∑ bc : B × f.ker, v bc.1) at hsum
  have hc : Fintype.card A = Fintype.card B * Fintype.card f.ker :=
    (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  rw [hsum, Fintype.sum_prod_type, hc, Nat.cast_mul]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hk : (Fintype.card f.ker : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_comm (Fintype.card B : ℂ), mul_div_mul_left _ _ hk]

/-- The mean of the conjugates depends only on the exact order of the letter. -/
theorem root_unit_mean_eq {k d : ℕ} [NeZero k] [NeZero d] (h : d ∣ k) {z : ℂ}
    (hz : IsPrimitiveRoot z d) :
    rootUnitMean k z = (moebius d : ℂ) / (Nat.totient d : ℂ) := by
  classical
  unfold rootUnitMean
  rw [← ZMod.card_units_eq_totient k, ← ZMod.card_units_eq_totient d]
  simp_rw [pow_eq_reduced h hz.pow_eq_one]
  rw [mean_of_surj (ZMod.unitsMap h) (ZMod.unitsMap_surjective h), sum_exact_unit_powers hz]

theorem root_unit_mean_one (k : ℕ) [NeZero k] : rootUnitMean k 1 = 1 := by
  rw [root_unit_mean_eq (one_dvd k) (IsPrimitiveRoot.one_right_iff.mpr rfl)]
  simp

private theorem mean_re_eq {k d : ℕ} [NeZero k] [NeZero d] (h : d ∣ k) {z : ℂ}
    (hz : IsPrimitiveRoot z d) :
    (rootUnitMean k z).re = (moebius d : ℝ) / (Nat.totient d : ℝ) := by
  rw [root_unit_mean_eq h hz,
    ← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

private theorem has_exact_order_above_one {k : ℕ} [NeZero k] {z : ℂ}
    (hz : z ^ k = 1) (hne : z ≠ 1) : ∃ d, 1 < d ∧ d ∣ k ∧ IsPrimitiveRoot z d := by
  obtain ⟨d, hd, hprim⟩ := IsPrimitiveRoot.exists_pos hz (NeZero.ne k)
  have hdne : d ≠ 1 := by
    rintro rfl
    exact hne (IsPrimitiveRoot.one_right_iff.mp hprim)
  exact ⟨d, by omega, hprim.2 k hz, hprim⟩

private theorem two_primes_of_moebius_pos {d : ℕ} (hd : 1 < d) (hμ : 0 < moebius d) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ∣ d ∧ s ∣ d ∧ r < s := by
  have hsq := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ.ne'
  let r := d.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrd : r ∣ d := Nat.minFac_dvd d
  obtain ⟨m, hm⟩ := hrd
  have hmne : m ≠ 1 := by
    rintro rfl
    have he : d = r := by simpa using hm
    rw [he, ArithmeticFunction.moebius_apply_prime hr] at hμ
    omega
  let s := m.minFac
  have hs : s.Prime := Nat.minFac_prime hmne
  have hsd : s ∣ d := by
    rw [hm]
    exact dvd_trans (Nat.minFac_dvd m) (Nat.dvd_mul_left m r)
  have hne : r ≠ s := by
    intro he
    have hrm : r ∣ m := he ▸ (Nat.minFac_dvd m)
    have hrr : r * r ∣ d := by rw [hm]; exact Nat.mul_dvd_mul_left r hrm
    exact hr.ne_one (Nat.isUnit_iff.mp (hsq r hrr))
  exact ⟨r, s, hr, hs, Nat.minFac_dvd d, hsd,
    lt_of_le_of_ne (Nat.minFac_le_of_dvd hs.two_le hsd) hne⟩

/-- The least available prime controls the negative part of the trace. -/
theorem root_unit_mean_re_lower {k p : ℕ} [NeZero k] {z : ℂ} (hz : z ^ k = 1)
    (hne : z ≠ 1) (hp : 1 < p) (hmin : ∀ r : ℕ, r.Prime → r ∣ k → p ≤ r) :
    -1 / ((p - 1 : ℕ) : ℝ) ≤ (rootUnitMean k z).re := by
  obtain ⟨d, hd, hdk, hprim⟩ := has_exact_order_above_one hz hne
  have : NeZero d := ⟨by omega⟩
  let r := d.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrd : r ∣ d := Nat.minFac_dvd d
  have hpd : p - 1 ≤ d.totient := by
    calc
      p - 1 ≤ r - 1 := Nat.sub_le_sub_right (hmin r hr (dvd_trans hrd hdk)) 1
      _ = r.totient := (Nat.totient_prime hr).symm
      _ ≤ d.totient := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hrd)
  have hμ : (-1 : ℤ) ≤ moebius d :=
    (abs_le.mp ArithmeticFunction.abs_moebius_le_one).1
  have hp0 : 0 < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp
  have hd0 : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
  rw [mean_re_eq hdk hprim]
  calc
    _ ≤ -1 / (d.totient : ℝ) := by
      apply (div_le_div_iff₀ hp0 hd0).2
      have hh : ((p - 1 : ℕ) : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast hpd
      linarith
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hμ) hd0.le

/-- A positive trace away from one has denominator at least `(p - 1)(q - 1)`. -/
theorem root_unit_mean_re_upper {k p q : ℕ} [NeZero k] {z : ℂ} (hz : z ^ k = 1)
    (hne : z ≠ 1) (hp : 1 < p) (hq : 1 < q)
    (hmin : ∀ r : ℕ, r.Prime → r ∣ k → p ≤ r)
    (hsecond : ∀ r s : ℕ, r.Prime → s.Prime → r ∣ k → s ∣ k → r < s → q ≤ s) :
    (rootUnitMean k z).re ≤ 1 / (((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ)) := by
  obtain ⟨d, hd, hdk, hprim⟩ := has_exact_order_above_one hz hne
  have : NeZero d := ⟨by omega⟩
  rw [mean_re_eq hdk hprim]
  have hp0 : 0 < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp
  have hq0 : 0 < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hq
  have hd0 : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
  by_cases hμ : (0 : ℤ) < moebius d
  · obtain ⟨r, s, hr, hs, hrd, hsd, hlt⟩ := two_primes_of_moebius_pos hd hμ
    have hco := (Nat.coprime_primes hr hs).mpr hlt.ne
    have hrsd := hco.mul_dvd_of_dvd_of_dvd hrd hsd
    have hdpq : (p - 1) * (q - 1) ≤ d.totient := by
      calc
        _ ≤ (r - 1) * (s - 1) := Nat.mul_le_mul
          (Nat.sub_le_sub_right (hmin r hr (dvd_trans hrd hdk)) 1)
          (Nat.sub_le_sub_right (hsecond r s hr hs (dvd_trans hrd hdk) (dvd_trans hsd hdk) hlt) 1)
        _ = (r * s).totient := by
          rw [Nat.totient_mul hco, Nat.totient_prime hr, Nat.totient_prime hs]
        _ ≤ d.totient :=
          Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hrsd)
    have hmc : moebius d ≤ 1 := (abs_le.mp ArithmeticFunction.abs_moebius_le_one).2
    calc
      _ ≤ 1 / (d.totient : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hmc) hd0.le
      _ ≤ _ := by
        apply (div_le_div_iff₀ hd0 (mul_pos hp0 hq0)).2
        simpa only [one_mul, ← Nat.cast_mul] using (show
          (((p - 1) * (q - 1) : ℕ) : ℝ) ≤ (d.totient : ℝ) by exact_mod_cast hdpq)
  · have h := div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (mul_pos hp0 hq0).le
    exact (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_gt hμ) hd0.le).trans h

/-- For prime-power alphabets the trace is nonpositive away from one. -/
theorem root_unit_mean_re_nonpos {k : ℕ} [NeZero k] {z : ℂ} (hz : z ^ k = 1) (hne : z ≠ 1)
    (hunique : ∀ r s : ℕ, r.Prime → s.Prime → r ∣ k → s ∣ k → r = s) :
    (rootUnitMean k z).re ≤ 0 := by
  obtain ⟨d, hd, hdk, hprim⟩ := has_exact_order_above_one hz hne
  have : NeZero d := ⟨by omega⟩
  rw [mean_re_eq hdk hprim]
  have hμ : moebius d ≤ 0 := by
    by_contra! hc
    obtain ⟨r, s, hr, hs, hrd, hsd, hlt⟩ := two_primes_of_moebius_pos hd hc
    exact hlt.ne (hunique r s hr hs (dvd_trans hrd hdk) (dvd_trans hsd hdk))
  exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hμ) (Nat.cast_nonneg _)

/-- An integral polynomial vanishing at one primitive root vanishes at each of them. -/
theorem signed_power_sum_transfer {k : ℕ} [NeZero k] {ζ ξ : ℂ}
    (hζ : IsPrimitiveRoot ζ k) (hξ : IsPrimitiveRoot ξ k)
    {ι : Type*} [Fintype ι] (e : ι → ℕ) (w : ι → ℤ)
    (h : ∑ i, (w i : ℂ) * ζ ^ e i = 0) :
    ∑ i, (w i : ℂ) * ξ ^ e i = 0 := by
  let f : Polynomial ℚ := ∑ i, Polynomial.monomial (e i) (w i : ℚ)
  have eval (t : ℂ) : (Polynomial.aeval t) f = ∑ i, (w i : ℂ) * t ^ e i := by
    simp [f, Polynomial.aeval_monomial]
  have hmin := minpoly.dvd ℚ ζ ((eval ζ).trans h)
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ (NeZero.pos k),
    Polynomial.cyclotomic_eq_minpoly_rat hξ (NeZero.pos k)] at hmin
  exact (eval ξ).symm.trans (minpoly.dvd_iff.mp hmin)

end ConductorDescent.Boundary
