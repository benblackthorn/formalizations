module

public import RFT31GraphWeights
public import RFT31GraphDual

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus

variable {n : ℕ} [NeZero n] {ω : ℂ}

theorem energy_transform (hω : IsPrimitiveRoot ω n) (u : ZMod n → ℂ) (k : ZMod n) :
    energy ω u k = transform ω (sparseLag u) k := by
  calc
    _ = ∑ j : ZMod n, ∑ i : ZMod n,
        character ω k i * u i * (starRingEnd ℂ) (character ω k j * u j) := by
      unfold energy transform
      rw [map_sum, Finset.mul_sum]
      simp only [Finset.sum_mul]
    _ = ∑ j : ZMod n, ∑ h : ZMod n,
        character ω k h * (u (j + h) * (starRingEnd ℂ) (u j)) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      symm
      refine Fintype.sum_equiv (Equiv.addLeft j) _ _ ?_
      intro h
      exact (transform_products hω u k j h).symm
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [transform, sparseLag, Finset.mul_sum]

theorem profile_eq (hω : IsPrimitiveRoot ω n) {x : ZMod n → ℂ} (hx : torsion x) :
    profile ω x = energy ω x := by
  funext k
  rw [energy_transform hω]
  have he : lag x = sparseLag x := by
    funext h
    simp only [lag, sparseLag, div_eq_mul_inv, fun j => torsion_star (hx j)]
  rw [profile, he]

theorem sparse_lag_membership (hω : IsPrimitiveRoot ω n) {K : Subfield ℂ} (hk : ω ∈ K)
    {u : ZMod n → ℂ} (hu : ∀ j, u j = 0 ∨ IsOfFinOrder (u j))
    (hw : ∀ k, energy ω u k ∈ K) (h : ZMod n) : sparseLag u h ∈ integers K := by
  refine ⟨in_field hω hk ?_ h, sparse_lag_integral hu h⟩
  intro k
  rw [← energy_transform hω]
  exact hw k

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus
