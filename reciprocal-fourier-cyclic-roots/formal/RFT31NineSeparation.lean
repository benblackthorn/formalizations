module

import RFT31NineParameters
public import RFT31NineReaderDefinitions
public import RFT31NineClassifier
import RFT31NineScoreCases
import RFT31NineInvariant

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

theorem identify_key (i : Index) (t : Time) (ht : IsUnit t) :
    identify (product (key i) t) = i.val := by
  obtain ⟨u, hu | hu⟩ := half_time t ht
  · rw [hu, ← quick_eq]
    exact Scores.all_readings i u
  · rw [hu, product_neg, ← quick_eq]
    exact Scores.all_readings i u

theorem separate (i j : Index) (h : Same (key i) (key j)) : i = j := by
  obtain ⟨g, hg, he⟩ := h
  have hj := identify_key j 1 isUnit_one
  rw [← he, invariant g hg, mul_one] at hj
  exact Fin.ext ((identify_key i g.time hg.1).symm.trans hj)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
