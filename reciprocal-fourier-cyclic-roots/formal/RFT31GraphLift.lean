module

public import RFT31GraphReduction
public import RFT31GraphCorr
import Mathlib.RingTheory.RootsOfUnity.Minpoly

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus

variable {n : ℕ} [NeZero n] {ω : ℂ}

variable {K : Subfield ℂ}

/-- Lift the two sparse weights in the *given* field, at the *same* prime. -/
theorem sparse_lift (hω : IsPrimitiveRoot ω n) (hk : ω ∈ K)
    {u : ZMod n → ℂ} (hu : ∀ j, u j = 0 ∨ IsOfFinOrder (u j))
    (hw : ∀ k, energy ω u k ∈ K)
    (P : Ideal (integers K)) (hp : P.IsPrime) {q a m : ℕ}
    (hq : q.Prime) (hn : n = q ^ a * m) (hP : (q : integers K) ∈ P)
    {k l : ZMod n} (he : k.val % m = l.val % m) :
    ∃ U V : integers K, (U : ℂ) = energy ω u k ∧ (V : ℂ) = energy ω u l ∧
      Ideal.Quotient.mk P U = Ideal.Quotient.mk P V := by
  let z : integers K := ⟨ω, hk, hω.isIntegral (NeZero.pos n)⟩
  let f (j : ZMod n) : integers K :=
    ⟨sparseLag u j, sparse_lag_membership hω hk hu hw j⟩
  let A (t : ZMod n) := ∑ j : ZMod n, (z ^ t.val) ^ j.val * f j
  have hz : z ^ n = 1 := by
    apply Subtype.ext
    change (integers K).subtype (z ^ n) = (integers K).subtype 1
    rw [map_pow, map_one]
    exact hω.pow_eq_one
  have ht (t : ZMod n) : (A t : ℂ) = energy ω u t := by
    change (integers K).subtype (A t) = _
    rw [energy_transform hω]
    simp only [A, map_sum, map_mul, map_pow]; rfl
  exact ⟨A k, A l, ht k, ht l, reduced_transform P hp hq hn hP he z hz f⟩

theorem same_nonzero (P : Ideal (integers K)) {u U V : integers K}
    (hn : Ideal.Quotient.mk P u ≠ 0)
    (he' : Ideal.Quotient.mk P U = Ideal.Quotient.mk P V)
    (hu : U = u) (hv : V = 0) : False := by
  apply hn
  rw [← hu, he', hv, map_zero]

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus
