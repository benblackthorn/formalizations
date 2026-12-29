module

public import Cyc22BalancedSites

/-!
# Reversible affine labels and the translated six-column mean
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount_card → band_size

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount → band

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open SevenOne.Balanced

/-- Coordinates before the scalar and translation are applied. -/
@[expose] def pull (y k : F) (T : Finset F) : Finset F :=
  Finset.univ.filter fun x : F => y+k*x ∈ T

theorem pull_mem {x y k : F} {T : Finset F} :
    x ∈ pull y k T ↔ y+k*x ∈ T := by
  simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The inverse is also used when reindexing a character sum. -/
@[expose] def changeOfLabel (y k : F) (hk : k ≠ 0) : F ≃ F where
  toFun x := y+k*x
  invFun t := k⁻¹*(t-y)
  left_inv x := by
    change k⁻¹ * (y + k*x - y) = x
    rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  right_inv t := by
    change y + k * (k⁻¹ * (t-y)) = t
    rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]
    ring

theorem restore (y : F) {k : F} (hk : k ≠ 0) (T : Finset F) :
    band y k (pull y k T) = T := by
  ext t
  rw [band_mem]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact pull_mem.mp hx
  · intro ht
    obtain ⟨x,hx⟩ := (changeOfLabel y k hk).surjective t
    change y+k*x = t at hx
    exact ⟨x, pull_mem.mpr (by rw [hx]; exact ht),hx⟩

theorem pull_card (y : F) {k : F} (hk : k ≠ 0) (T : Finset F) :
    (pull y k T).card = T.card := by
  rw [← band_size y _ hk (pull y k T), restore y hk]

/-- Sum of the six long residues divided by six. -/
@[expose] def sixMean (T : Finset F) : F := (∑ t ∈ T, t) / 6

theorem long_sum {T : Finset F} (h : T.card = 6) {k : F} (hk : k ≠ 0) :
    ∑ x ∈ pull (sixMean T) k T, x = 0 := by
  let z := sixMean T
  have he : ∑ t ∈ T, t = 6*z + k * ∑ x ∈ pull z k T, x := by
    calc
      _ = ∑ t ∈ band z k (pull z k T), t := by rw [restore z hk]
      _ = ∑ x ∈ pull z k T, (z+k*x) := by
        rw [band, Finset.sum_image (affine_inj z hk).injOn]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
          nsmul_eq_mul, pull_card z hk, h, Nat.cast_ofNat]
  have hz : 6*z = ∑ t ∈ T, t := by
    unfold z sixMean
    rw [mul_comm]
    exact div_mul_cancel₀ _ (by decide : (6:F) ≠ 0)
  rw [hz] at he
  exact (mul_eq_zero.mp (add_left_cancel (show
    (∑ t ∈ T, t) + k * ∑ x ∈ pull z k T, x = (∑ t ∈ T, t) + 0 by
      rw [add_zero]
      exact he.symm))).resolve_left hk

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
