module

public import ConductorDescent.SmallNorm.SeptDiscrepancy
public import ConductorDescent.SmallNorm.SeptLag

/-!
# Translating the discrepancy

The congruence at the principal class extends to the classes
of all twenty-first roots. A class outside those roots has
the same discrepancy as each of its seventh-root translates.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

open Boundary

universe u

variable {G : Type u} [Group G] [Fintype G] {e : Fin 10 ≃ G} {d : Bool}
  {x y : G} {A B : G → ℂ} {q s : ℂ} {f g u v : ℕ → ℕ}

omit [Fintype G] in
private theorem nontrivial (c : Clock d e) (r : Fin 9) : e r.succ ≠ 1 :=
  fun eq => Fin.succ_ne_zero r (e.injective (eq.trans c.one.symm))

private theorem count (c : Clock d e) (x y : G) (ne : q ^ 3 ≠ 1) (j : ℕ) (r : Fin 9) :
    pooled A B (e r.succ) (q * root 3 ^ j) =
      ratios (based e x A) d q j r + ratios (based e y B) d q j r := by
  have nz : 1 ≠ q * root 3 ^ j := by
    intro eq
    have p := congrArg (· ^ 3) eq
    rw [one_pow, mul_pow, period_cube, mul_one] at p
    exact ne p.symm
  rw [pooled, ite_eq_right nz, zero_add, c.count x A, c.count y B]
  rfl

private theorem base (c : Clock d e) (r : Fin 9)
    (a0 : Balanced 1 (ratios (based e x A) d 1) (ratios (based e y B) d 1))
    (hq : q ^ 3 = 1) : pooled A B (e r.succ) q % 5 = pooled A B (e r.succ) 1 % 5 := by
  obtain ⟨j, hj, eq⟩ := prim.eq_pow_of_pow_eq_one hq
  rw [← eq]
  by_cases zero : j = 0
  · rw [zero, pow_zero]
  have ne : 1 ≠ root 3 ^ j := by
    intro h
    exact zero (prim.pow_inj hj (by decide : 0 < 3) (h.symm.trans (pow_zero _).symm))
  rw [pooled, pooled, ite_eq_right ne, ite_eq_left rfl, zero_add, c.count x A, c.count y B,
    c.count x A, c.count y B]
  simpa only [ratios, one_mul, pow_zero, mul_one] using (a0 j (by omega) hj r).symm

theorem interior (c : Clock d e) (h : Uniform A B)
    (a0 : Balanced 1 (ratios (based e x A) d 1) (ratios (based e y B) d 1))
    (ne : q ^ 3 ≠ 1) (inside : q ^ 21 = 1) :
    Balanced 0 (ratios (based e x A) d q) (ratios (based e y B) d q) := by
  intro j _ _ r
  have small : (q ^ 7) ^ 3 = 1 := by rw [← pow_mul]; exact inside
  have big : q ^ 15 ∈ roots 7 := by
    change (q ^ 15) ^ 7 = 1
    rw [← pow_mul, show 15 * 7 = 21 * 5 by decide, pow_mul, inside, one_pow]
  have eq (i : ℕ) : (q ^ 7 * root 3 ^ i) ^ 3 = 1 := by rw [mul_pow, period_cube, small, mul_one]
  have out (i : ℕ) : q ^ 15 * (q ^ 7 * root 3 ^ i) = q * root 3 ^ i := by
    rw [← mul_assoc, ← pow_add, show 15 + 7 = 21 + 1 by decide, pow_succ, inside, one_mul]
  have mixed := h (e r.succ) (nontrivial c r) _ _ ((eq 0).trans (eq j).symm) _ big
  rw [out j, out 0, count c x y ne j r, count c x y ne 0 r] at mixed
  have := base c r a0 (eq 0)
  have := base c r a0 (eq j)
  omega

theorem shift_discrepancy (c : Clock d e) (h : Uniform A B) (hs : s ∈ roots 7)
    (ne : q ^ 3 ≠ 1) (other : (s * q) ^ 3 ≠ 1)
    (a0 : Reads (ratios (based e x A) d q) f)
    (b0 : Reads (ratios (based e y B) d q) g)
    (a1 : Reads (ratios (based e x A) d (s * q)) u)
    (b1 : Reads (ratios (based e y B) d (s * q)) v) :
    discrepancy (ratios (based e x A) d q) (ratios (based e y B) d q) =
      discrepancy (ratios (based e x A) d (s * q)) (ratios (based e y B) d (s * q)) := by
  apply discrepancy_eq a0 b0 a1 b1
  intro j _ r
  have mixed := h (e r.succ) (nontrivial c r) (q * root 3 ^ 0) (q * root 3 ^ j)
    (by rw [mul_pow, mul_pow, period_cube, period_cube]) s hs
  rw [← mul_assoc, ← mul_assoc, count c x y ne 0 r, count c x y ne j r,
    count c x y other j r, count c x y other 0 r] at mixed
  exact mixed

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
