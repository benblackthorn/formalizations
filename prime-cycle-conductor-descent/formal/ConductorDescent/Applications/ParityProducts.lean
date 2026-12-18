module

public import ConductorDescent.Applications.LetterPositions
public import ConductorDescent.Applications.TimeParity

/-!
# Coupled signs on a pair of inverse labels

The signed position moment maps under the order-two time character
to a product of parity signs. For each color multiply the signs on
its occurrences and those on the inverse color in the two rows.
The resulting product is independent of the color.
-/

public section

namespace ConductorDescent

variable {A B : CyclicTime 24 → ℂ}

private theorem product_of_sum {ι : Type*} (T : Finset ι) (f : ι → ZMod 24) :
    timeParity (Multiplicative.ofAdd (∑ i ∈ T, f i)) =
      ∏ i ∈ T, timeParity (Multiplicative.ofAdd (f i)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact parity_one
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ofAdd_add, parity_mul, ih]

/-- Product of the signs on the occurrences of one letter. -/
@[expose]
noncomputable def parityProduct (W : CyclicTime 24 → ℂ) (z : ℂ) : ℤ :=
  ∏ i ∈ Finset.univ.filter (fun i => W i = z), timeParity i

theorem parity_of_moment (W : CyclicTime 24 → ℂ) (z : ℂ) :
    timeParity (Multiplicative.ofAdd (siteMoment W z)) = parityProduct W z := by
  rw [siteMoment, ← Finset.sum_filter, product_of_sum]
  rfl

private theorem product_moment (A B : CyclicTime 24 → ℂ) (z : ℂ) :
    timeParity (Multiplicative.ofAdd (signedMoment A B z)) =
      parityProduct A z * parityProduct A z⁻¹ * (parityProduct B z * parityProduct B z⁻¹) := by
  rw [signedMoment, ofAdd_add, ofAdd_sub, ofAdd_sub, div_eq_mul_inv, div_eq_mul_inv,
    parity_mul, parity_mul, parity_mul, parity_inv, parity_inv, parity_of_moment,
    parity_of_moment, parity_of_moment, parity_of_moment]

/-- For nonzero letters with fifth power other than one, the pooled sign product
depends only on the fifth power. -/
theorem SplitPair.coupled_signs {r : ℕ} (hp : SplitPair r A B)
    {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (hg : z ^ 5 ≠ 1) (he : z ^ 5 = w ^ 5) :
    parityProduct A z * parityProduct A z⁻¹ * (parityProduct B z * parityProduct B z⁻¹) =
    parityProduct A w * parityProduct A w⁻¹ * (parityProduct B w * parityProduct B w⁻¹) := by
  rw [← product_moment, ← product_moment, hp.moment_balance hz hw hg he]

end ConductorDescent
