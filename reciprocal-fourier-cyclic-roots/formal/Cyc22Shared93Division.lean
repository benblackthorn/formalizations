module

public import Cyc22Shared93Residue

public section

open scoped BigOperators

namespace Cyc22.Shared93.Jet

variable {q : ℂ}

/-- Difference between the character value at one and unity. -/
@[expose] noncomputable def slope (q : ℂ) : ℂ := W q 1 - 1

theorem slope_ne (hq : IsPrimitiveRoot q 22) : slope q ≠ 0 :=
  sub_ne_zero.mpr (W_ne hq (by decide : (1 : Key) ≠ 0))

private def series (n : ℕ) : Coeff := fun t =>
  ∑ j ∈ Finset.range n, pulse (j : Key) t

private theorem series_eval (hq : IsPrimitiveRoot q 22) (n : ℕ) :
    slope q * ev q (series n) = W q (n : Key) - 1 := by
  unfold ev series
  rw [mass_sum]
  simp only [mass_pulse]
  induction n with
  | zero => simp [W_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ, W_add hq]
    unfold slope
    ring

/-- Subtracting a constant coefficient vector does not change the
complex value. If its augmentation was zero, the new sum is zero
in the integers, not merely modulo 11. -/
private theorem balance (hq : IsPrimitiveRoot q 22) (c : Coeff) (h : aug c = 0) :
    ∃ t : Coeff, (∑ i : Key, t i) = 0 ∧ ev q c = ev q t := by
  have hz : ((∑ i : Key, c i : ℤ) : Key) = 0 := by
    simpa [aug, mass] using h
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp hz
  let k : Coeff := fun _ => b
  refine ⟨c-k, ?_, ?_⟩
  · have hcard : Fintype.card Key = 11 := by decide
    simp only [Pi.sub_apply, k, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, hcard, nsmul_eq_mul, hb, sub_self]
  · have kill : mass k (W q) = 0 := by
      change (∑ i : Key, W q i * (b : ℂ)) = 0
      rw [← Finset.sum_mul, period hq, zero_mul]
    unfold ev
    rw [mass_sub, kill, sub_zero]

/-- Exact division in the integral span, not division after reduction. -/
theorem divide (hq : IsPrimitiveRoot q 22) (c : Coeff) (h : aug c = 0) :
    ∃ d : Coeff, ev q c = slope q * ev q d := by
  obtain ⟨t, zero, ht⟩ := balance hq c h
  let d (i : Key) := scale (t i) (series i.val)
  refine ⟨fun u => ∑ i : Key, d i u, ?_⟩
  have hz : (∑ i : Key, (t i : ℂ)) = 0 := by rw [← Int.cast_sum, zero, Int.cast_zero]
  have read : ∀ i : Key, (i.val : Key) = i := by decide
  rw [ht]
  unfold ev
  rw [mass_sum, Finset.mul_sum]
  calc
    _ = ∑ i : Key, (W q i * (t i : ℂ) - (t i : ℂ)) := by
      unfold mass
      rw [Finset.sum_sub_distrib, hz, sub_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show d i = scale (t i) (series i.val) by rfl, mass_scale]
      have e := series_eval hq i.val
      rw [read] at e
      calc
        _ = (t i : ℂ) * (W q i - 1) := by ring
        _ = (t i : ℂ) * (slope q * ev q (series i.val)) := by rw [e]
        _ = _ := by unfold ev; ring

end Cyc22.Shared93.Jet
