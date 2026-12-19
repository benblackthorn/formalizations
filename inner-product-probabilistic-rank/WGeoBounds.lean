module

public import OAITensorPrice
public import WalshRank

import OAITensorPriceWidth
import WGeoAveraging
import WGeoCopy
import WGeoObstruction
import WGeoRank
import WGeoSparse

/-! # Reading the wire estimates on the paper's finite index spaces -/

public section
open Classical OAI.NumberTheory.Transcendence.Tensor

namespace WalshRank.Bridge

/-- Unfolding the two relations gives the same finite local maps at each site. -/
theorem cost_iff {X : Type} (L : Layout Plane X) (T : X → ℂ) (P : ℝ) :
    Cost L.rel T P ↔ TP L T P := Iff.rfl

theorem copy_labels : Copy := by
  intro X I _ _ _ L T P a b c d i j v u g h hi hj hv hu hg hh he ht
  exact tp_copy_two hi hj hv hu hg hh he (width_quad a b c d) ht

theorem rank_cost : RankCost := by
  intro n M s x ρ _ _ hxs hρ hr
  have h := tp_rank M s x ρ hxs hρ hr
  rw [bits_word] at h
  exact h

theorem sparse_cost : SparseCost := by
  intro n M s y ρ _ hy hy1 _ hr
  have h := tp_sparse M s y ρ hy hy1 hr
  rw [bits_word] at h
  exact h

theorem grid_bound : GridBound := by
  intro W C a g _ ha hg h
  exact no_grid_discount W C ha hg h

theorem sample_mean : SampleMean := by
  intro A Ω _ _ _ X Y B hmean hmass q hq
  exact sample_phaseMat X Y B hmean hmass q hq

end WalshRank.Bridge
