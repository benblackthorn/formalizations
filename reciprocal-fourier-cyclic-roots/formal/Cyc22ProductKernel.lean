module

public import Cyc22ProductChart
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- The positive, unscaled transform in any commutative complex algebra.
   Characters are first compared in ℂ; cancellation is not done in R. -/
noncomputable section
namespace Cyc22.LengthInterface.Cycle
open scoped BigOperators Classical

variable {q : ℂ}

private def phase (q : ℂ) (t : G) : ℂ := q ^ t.val

private theorem phase_nat (hq : IsPrimitiveRoot q 22) (n : ℕ) :
    phase q (n : G) = q ^ n := by
  unfold phase
  rw [ZMod.val_natCast]
  calc
    _ = q ^ (n % 22 + 22 * (n / 22)) := by
      rw [pow_add, pow_mul, hq.pow_eq_one, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

private theorem phase_add (hq : IsPrimitiveRoot q 22) (i j : G) :
    phase q (i + j) = phase q i * phase q j := by
  have h := phase_nat hq (i.val + j.val)
  rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, pow_add] at h
  exact h

private theorem phase_mul (hq : IsPrimitiveRoot q 22) (i j : G) :
    phase q (i * j) = coeff q i j := by
  have h := phase_nat hq (i.val * j.val)
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
  exact h

private theorem merge (hq : IsPrimitiveRoot q 22) (i j k l a b : G)
    (e : i * j + k * l = a * b) :
    coeff q i j * coeff q k l = coeff q a b := by
  rw [← phase_mul hq, ← phase_mul hq k l, ← phase_add hq, e, phase_mul hq]

theorem sum_translate {S : Type} [AddCommMonoid S] (a : G) (f : G → S) :
    (∑ i : G, f (a + i)) = ∑ i : G, f i := by
  let e : G ≃ G := ⟨fun i => a + i, fun i => i - a,
    by intro i; ring, by intro i; ring⟩
  exact e.sum_comp f

private theorem row_sum (hq : IsPrimitiveRoot q 22) (u : G) :
    (∑ i : G, coeff q u i) = if u = 0 then (22 : ℂ) else 0 := by
  by_cases hu : u = 0
  · subst u
    simp [coeff, G, ZMod.card, nsmul_eq_mul]
  rw [ite_eq_right hu]
  have hn : coeff q u 1 ≠ 1 := by
    rw [← phase_mul hq, mul_one]
    exact hq.pow_ne_one_of_pos_of_lt (mt (ZMod.val_eq_zero u).mp hu) (ZMod.val_lt u)
  have h : (coeff q u 1 - 1) * (∑ i : G, coeff q u i) = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
    calc
      _ = ∑ i : G, coeff q u (1 + i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact merge hq u 1 u i u (1 + i) (by ring)
      _ = _ := sum_translate 1 (coeff q u)
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn)

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Fourier coefficient mapped into the target complex algebra. -/
@[expose] def ker (q : ℂ) (i j : G) : R := algebraMap ℂ R (coeff q i j)
/-- Fourier transform of an algebra-valued vector. -/
@[expose] def ft (q : ℂ) (v : G → R) (i : G) : R := ∑ j : G, ker q i j * v j

theorem ker_merge (hq : IsPrimitiveRoot q 22) (i j k l a b : G)
    (e : i * j + k * l = a * b) : (ker q i j : R) * ker q k l = ker q a b := by
  unfold ker
  rw [← map_mul, merge hq i j k l a b e]

theorem ker_symm (q : ℂ) (i j : G) : (ker q i j : R) = ker q j i := by
  unfold ker coeff
  rw [Nat.mul_comm]

theorem ker_neg (hq : IsPrimitiveRoot q 22) (i j : G) :
    (ker q (-i) (-j) : R) = ker q i j := by
  unfold ker
  rw [← phase_mul hq, neg_mul_neg, phase_mul hq]

theorem orthogonal (hq : IsPrimitiveRoot q 22) (j k : G) :
    (∑ i : G, (ker q j i : R) * ker q i k) = if k = -j then (22 : R) else 0 := by
  calc
    _ = ∑ i : G, (ker q (j + k) i : R) := by
      apply Finset.sum_congr rfl
      intro i _
      exact ker_merge hq j i i k (j + k) i (by ring)
    _ = algebraMap ℂ R (∑ i : G, coeff q (j + k) i) := by
      simp only [ker, map_sum]
    _ = _ := by
      rw [row_sum hq]
      have e : j + k = 0 ↔ k = -j := by rw [eq_neg_iff_add_eq_zero, add_comm j k]
      by_cases h : k = -j
      · rw [ite_eq_left (e.mpr h), ite_eq_left h, map_ofNat]
      · rw [ite_eq_right (mt e.mp h), ite_eq_right h, map_zero]

theorem twice (hq : IsPrimitiveRoot q 22) (v : G → R) (j : G) :
    ft q (ft q v) j = 22 * v (-j) := by
  unfold ft
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k : G, (if k = -j then (22 : R) else 0) * v k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_mul, orthogonal hq]
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem (-j) (Finset.mem_univ _)]
      · rw [ite_eq_left rfl]
      · intro k _ hn
        rw [ite_eq_right hn, zero_mul]

end Cyc22.LengthInterface.Cycle
end
