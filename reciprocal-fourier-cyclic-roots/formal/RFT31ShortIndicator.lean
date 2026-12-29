module

public import RFT31ShortStatement
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Ring.GeomSum

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.ShortRelation

open scoped Classical

variable {ι : Type} {s : Finset ι} {a : ι → ℤ} {z : ι → ℂ} {N M p e : ℕ}

theorem nonzero {t : ℂ} (hp : 0 < p) (ht : t ^ p = 1) : t ≠ 0 := by
  intro h
  rw [h, zero_pow hp.ne'] at ht
  exact zero_ne_one ht

theorem geometric {v t : ℂ} (hp : 0 < p) (hv : v ^ p = 1) (ht : t ^ p = 1) :
    (∑ j ∈ Finset.range p, (v / t) ^ j) = if v = t then (p : ℂ) else 0 := by
  have hn := nonzero hp ht
  by_cases h : v = t
  · subst v
    simp [div_self hn]
  rw [ite_eq_right h]
  have hne : v / t - 1 ≠ 0 := sub_ne_zero.mpr (mt (div_eq_one_iff_eq hn).mp h)
  have hz := geom_sum_mul (v / t) p
  rw [div_pow, hv, ht, div_one, sub_self] at hz
  exact (mul_eq_zero.mp hz).resolve_right hne

/-- Weighted power sum at an exponent in the specified progression. -/
noncomputable abbrev moment (s : Finset ι) (a : ι → ℤ) (z : ι → ℂ) (e j : ℕ) :=
  ∑ i ∈ s, (a i : ℂ) * z i ^ (1 + e * j)

theorem filter_identity (hp : 0 < p) (hz : ∀ i ∈ s, z i ^ (e * p) = 1)
    (a : ι → ℤ) {t : ℂ} (ht : t ^ p = 1) :
    (∑ j ∈ Finset.range p, moment s a z e j / t ^ j) =
      weighted (piece s z e t) a z * (p : ℂ) := by
  simp only [moment, Finset.sum_div]
  rw [Finset.sum_comm]
  unfold weighted piece
  rw [Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hu : (z i ^ e) ^ p = 1 := by rw [← pow_mul, hz i hi]
  calc
    _ = (a i : ℂ) * z i * ∑ j ∈ Finset.range p, (z i ^ e / t) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [pow_add, pow_one, pow_mul, div_pow, ← mul_assoc, mul_div_assoc]
    _ = _ := by
      rw [geometric hp hu ht]
      split <;> simp

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.ShortRelation
