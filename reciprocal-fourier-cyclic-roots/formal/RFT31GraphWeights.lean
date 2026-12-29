module

public import RFT31GraphFourier
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus

variable {n : ℕ} [NeZero n] {ω : ℂ}

theorem torsion_unit {u : ℂ} (hu : IsOfFinOrder u) :
    u * (starRingEnd ℂ) u = 1 := by
  obtain ⟨a, ha, he⟩ := hu.exists_pow_eq_one
  rw [mul_comm, Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one he ha.ne']
  simp

theorem torsion_ne {u : ℂ} (hu : IsOfFinOrder u) : u ≠ 0 := by
  intro he
  have ha := torsion_unit hu
  rw [he, zero_mul] at ha
  exact zero_ne_one ha

theorem torsion_star {u : ℂ} (hu : IsOfFinOrder u) : (starRingEnd ℂ) u = u⁻¹ := by
  apply mul_left_cancel₀ (torsion_ne hu)
  rw [torsion_unit hu, mul_inv_cancel₀ (torsion_ne hu)]

theorem sparse_integral {u : ℂ} (hu : u = 0 ∨ IsOfFinOrder u) : IsIntegral ℤ u := by
  rcases hu with rfl | hf
  · exact isIntegral_zero
  · exact (IsPrimitiveRoot.orderOf u).isIntegral (orderOf_pos_iff.mpr hf)

theorem sparse_star {u : ℂ} (hu : u = 0 ∨ IsOfFinOrder u) :
    (starRingEnd ℂ) u = 0 ∨ IsOfFinOrder ((starRingEnd ℂ) u) := by
  rcases hu with rfl | hf
  · exact Or.inl (map_zero _)
  · obtain ⟨m, hm, he⟩ := hf.exists_pow_eq_one
    exact Or.inr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨m, hm, by rw [← map_pow, he, map_one]⟩)

/-- Cyclic autocorrelation with conjugation on the unshifted factor. -/
noncomputable abbrev sparseLag (u : ZMod n → ℂ) (h : ZMod n) : ℂ :=
  ∑ j, u (j + h) * (starRingEnd ℂ) (u j)

theorem sparse_lag_integral {u : ZMod n → ℂ} (hu : ∀ j, u j = 0 ∨ IsOfFinOrder (u j))
    (h : ZMod n) : IsIntegral ℤ (sparseLag u h) :=
  IsIntegral.sum _ fun j _ =>
    (sparse_integral (hu (j + h))).mul (sparse_integral (sparse_star (hu j)))

theorem step (hω : IsPrimitiveRoot ω n) (k j h : ZMod n) :
    character ω k (j + h) * (starRingEnd ℂ) (character ω k j) = character ω k h := by
  have hp : IsOfFinOrder (character ω k j) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨n, NeZero.pos n, ?_⟩
    unfold character
    rw [pow_flip _ j.val n, pow_flip ω k.val n, hω.pow_eq_one, one_pow, one_pow]
  rw [character_add hω, mul_comm (character ω k j), mul_assoc, torsion_unit hp, mul_one]

theorem transform_products (hω : IsPrimitiveRoot ω n) (u : ZMod n → ℂ)
    (k j h : ZMod n) :
    character ω k (j + h) * u (j + h) * (starRingEnd ℂ) (character ω k j * u j) =
      character ω k h * (u (j + h) * (starRingEnd ℂ) (u j)) := by
  rw [map_mul, mul_mul_mul_comm, step hω]

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus
