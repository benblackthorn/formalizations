module

public import RFT31P17Statement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P26Transport

/-- The exact archived subset test is invariant under relabelling the weights. -/
theorem passes_of_equiv (e : Time ≃ Time) (A B : Time → ℂ)
    (hweight : ∀ k, A k = B (e k)) (hB : P17.passes B) : P17.passes A := by
  classical
  intro S z hsum
  have hmapped : (∑ k ∈ S.map e.toEmbedding, B k) = 26 * (z : ℂ) := by
    rw [Finset.sum_map]
    change (∑ k ∈ S, B (e k)) = 26 * (z : ℂ)
    simpa only [← hweight] using hsum
  rcases hB (S.map e.toEmbedding) z hmapped with hzero | hfull
  · apply Or.inl
    ext k
    simp only [Finset.notMem_empty, iff_false]
    intro hk
    have he : e k ∈ S.map e.toEmbedding := Finset.mem_map.mpr ⟨k, hk, rfl⟩
    rw [hzero] at he
    simp at he
  · apply Or.inr
    ext k
    simp only [Finset.mem_univ, iff_true]
    have he : e k ∈ S.map e.toEmbedding := by rw [hfull]; exact Finset.mem_univ _
    obtain ⟨j, hj, heq⟩ := Finset.mem_map.mp he
    have hjk : j = k := e.injective heq
    simpa only [hjk] using hj

/-- Keep even original addresses; negate odd addresses modulo 26. -/
@[expose] def parityAddress (k : Time) : Time :=
  if k.val % 2 = 0 then k else -k

theorem parityAddress_twice : ∀ k : Time, parityAddress (parityAddress k) = k := by
  decide

/-- The inverse is the same address shuffle. -/
@[expose] def parityEquiv : Time ≃ Time where
  toFun := parityAddress
  invFun := parityAddress
  left_inv := parityAddress_twice
  right_inv := parityAddress_twice

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P26Transport
end
