module

public import RFT31CubePrice
import Mathlib.Tactic.IntervalCases

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal

open CongruenceTorus.ShortRelation
open scoped Classical

variable {s : ℕ} {ρ x y : ℂ}

variable {u : ℂ}

theorem price_one {a b : ℤ} (h : price a b = 1) :
    (a = -1 ∧ b = -1) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = -1) ∨
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by
  obtain ⟨hal, har⟩ := tiny_coord h
  have h' : price b a = 1 := by
    rw [price] at h ⊢
    linear_combination h
  obtain ⟨hbl, hbr⟩ := tiny_coord h'
  interval_cases a <;> interval_cases b <;> norm_num [price] at h <;> decide

theorem small_shape (hu : IsPrimitiveRoot u 3) {a b : ℤ} (h : price a b = 1) :
    ∃ z : ℂ, z ^ 3 = 1 ∧ ((a : ℂ) + (b : ℂ) * u = z ∨ (a : ℂ) + (b : ℂ) * u = -z) := by
  have hh : (u^2)^3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hu.pow_eq_one, one_pow]
  rcases price_one h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨u^2, hh, Or.inl ?_⟩
    rw [Int.cast_neg, Int.cast_one]
    linear_combination -(triangle hu)
  · exact ⟨1, one_pow _, Or.inr (by simp)⟩
  · exact ⟨u, hu.pow_eq_one, Or.inr (by simp)⟩
  · exact ⟨u, hu.pow_eq_one, Or.inl (by simp)⟩
  · exact ⟨1, one_pow _, Or.inl (by simp)⟩
  · refine ⟨u^2, hh, Or.inr ?_⟩
    rw [Int.cast_one]
    linear_combination triangle hu

theorem sector_color (hu : IsPrimitiveRoot u 3) (e : Packet s) {c : ℂ}
    (hc : c ∈ classes e) (h : mass (sector e c) = 1) :
    signedColor s (sector e c) := by
  obtain ⟨v, hv, a, b, he⟩ := sector_shape hu e hc
  rw [he, mass_mul, mass_price hu, mass_color hv, mul_one] at h
  have hp : price a b = 1 := by
    apply (Int.cast_injective (α := ℂ))
    rw [Int.cast_one]
    exact h
  obtain ⟨z, hz, ha⟩ := small_shape hu hp
  refine ⟨z*v, ?_, ?_⟩
  · rw [mul_pow, hv, mul_one, pow_succ' 3 s, pow_mul, hz, one_pow]
  · rcases ha with ha | ha
    · exact Or.inl (by rw [he, ha])
    · exact Or.inr (by rw [he, ha, neg_mul])

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal
