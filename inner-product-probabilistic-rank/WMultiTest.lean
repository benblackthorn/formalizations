module

public import WalshRank

import WMultiDecay
import WMultiLift
import WMultiPower
import WMultiProduct

/-! # The sum test -/

public section
noncomputable section

namespace WalshRank.Product

/-- After conditioning on sums, the product of all pairs has one error budget. -/
theorem sum_test : SumTest := by
  refine ⟨1 / 16777216, by norm_num, ?_⟩
  intro n p r U V _ _ μ ν a b D E F u v _ hp hev hr hμ hm hν hsum hd he ha hb hsg hf hu hv
  obtain ⟨s, t, w, z, hw, hz, hs⟩ :=
    grid_compress μ ν a b D E F u v hp hev hμ hm hν hsum hd he ha hb hu hv
  obtain ⟨hsg', hf'⟩ := grid_lift F hsg hr hf product_rank s t
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply (le_abs_self _).trans
  simpa only [Nat.cast_pow] using
    product_decay (one_le_pow₀ hp : 1 ≤ p ^ 2) hr hsg' hf' w z hw hz

end WalshRank.Product
