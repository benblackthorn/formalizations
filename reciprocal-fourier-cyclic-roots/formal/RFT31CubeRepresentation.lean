module

public import RFT31CubeEvaluation

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal

open CongruenceTorus.ShortRelation
open scoped Classical

variable {s : ℕ} {ρ x y : ℂ}

/-- Subring induction includes products and additive inverses. No assumption
about the sign or uniqueness of an occurrence list is needed. -/
theorem represent (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) (hx : x ∈ palette ρ) :
    ∃ e : Packet s, value e = x := by
  induction hx using Subring.closure_induction with
  | mem z hz =>
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact ⟨singleton _ 1 _ hρ.pow_eq_one, by rw [value_singleton, Int.cast_one, one_mul]⟩
  | zero => exact ⟨scalar _ 0, by rw [value_scalar, Int.cast_zero]⟩
  | one => exact ⟨scalar _ 1, by rw [value_scalar, Int.cast_one]⟩
  | add _ _ _ _ he hf =>
    obtain ⟨e, rfl⟩ := he
    obtain ⟨f, rfl⟩ := hf
    exact ⟨add e f, value_add _ _⟩
  | neg _ _ he =>
    obtain ⟨e, rfl⟩ := he
    exact ⟨product (scalar _ (-1)) e, by
      rw [value_product, value_scalar, Int.cast_neg, Int.cast_one, neg_one_mul]⟩
  | mul _ _ _ _ he hf =>
    obtain ⟨e, rfl⟩ := he
    obtain ⟨f, rfl⟩ := hf
    exact ⟨product e f, value_product _ _⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal
