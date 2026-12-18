module

public import ConductorDescent.Applications.BlockSpectrum
public import ConductorDescent.Applications.DifferenceCounts
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# A single block product cannot vanish modulo five

In the algebraic closure of the field with five elements both
binary indicators are nonzero at the primitive time character.
Their product evaluates the table of difference counts.
-/

public section

namespace ConductorDescent

open BinaryOverlap

variable {S T : Finset (ZMod 29)}

private theorem char_difference {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω 29) (x y : ZMod 29) :
    χ ω (x - y) = ω ^ x.val * (ω⁻¹) ^ y.val := by
  rw [inv_pow, ← div_eq_mul_inv]
  apply (eq_div_iff (pow_ne_zero _ (hω.ne_zero (by decide)))).mpr
  change χ ω (x - y) * χ ω y = χ ω x
  rw [← char_add hω, sub_add_cancel]

theorem difference_transform {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω 29) (S T : Finset (ZMod 29)) :
    (∑ x ∈ S, ω ^ x.val) * (∑ y ∈ T, (ω⁻¹) ^ y.val) =
      ∑ d, (differenceCount S T d : K) * χ ω d := by
  let g (p : ZMod 29 × ZMod 29) := p.1 - p.2
  have he : (∑ p ∈ S ×ˢ T, χ ω (g p)) = ∑ d, (differenceCount S T d : K) * χ ω d := by
    rw [← Finset.sum_fiberwise _ g]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [differenceCount, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun p hp => ?_
    exact congrArg (χ ω) (Finset.mem_filter.mp hp).2
  rw [Finset.sum_product] at he
  simp_rw [g, char_difference hω] at he
  rw [Finset.sum_mul_sum]
  exact he

/-- Some directed difference count is nonzero modulo five for any
two full or punctured blocks. -/
theorem nonzero_block_product (hs : BlockSize S) (ht : BlockSize T) :
    ¬ ∀ d, 5 ∣ differenceCount S T d := by
  intro h
  have : NeZero (↑(29 : ℕ) : ZMod 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot
    (AlgebraicClosure (ZMod 5)) 29
  apply mul_ne_zero (hs.spectrum hω) (ht.spectrum hω.inv)
  rw [difference_transform hω]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [(CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod 5)) 5 _).mpr (h d), zero_mul]

end ConductorDescent
