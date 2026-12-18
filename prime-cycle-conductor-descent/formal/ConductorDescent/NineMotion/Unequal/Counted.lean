module

import ConductorDescent.NineMotion.Unequal.Counts1
import ConductorDescent.NineMotion.Unequal.Counts2
import ConductorDescent.NineMotion.Unequal.Counts3
public import ConductorDescent.NineMotion.Unequal.Counts4

/-!
# Total number of large-product triples
-/

public section

namespace ConductorDescent.NineMotion.Unequal

private structure Chunk (a n c : ℕ) : Prop where
  checked : census a n = c

private theorem chunk {a n c : ℕ} (h : census a n = c) : Chunk a n c := ⟨h⟩

private theorem join {a x y n m : ℕ} (h₁ : Chunk a x n) (h₂ : Chunk (a+x) y m) :
    Chunk a (x+y) (n+m) := by
  constructor
  rw [← h₁.checked, ← h₂.checked]
  simp only [census, OddCatalog.total_sum, Finset.sum_range_add, Nat.add_assoc]

private theorem group0 : Chunk 0 1280 367451 :=
  join (join (join (chunk census_0) (chunk census_128))
      (join (chunk census_256) (join (chunk census_384) (chunk census_512))))
    (join (join (chunk census_640) (chunk census_768))
      (join (chunk census_896) (join (chunk census_1024) (chunk census_1152))))

private theorem group1 : Chunk 1280 1280 147939 :=
  join (join (join (chunk census_1280) (chunk census_1408))
      (join (chunk census_1536) (join (chunk census_1664) (chunk census_1792))))
    (join (join (chunk census_1920) (chunk census_2048))
      (join (chunk census_2176) (join (chunk census_2304) (chunk census_2432))))

private theorem group2 : Chunk 2560 1280 130432 :=
  join (join (join (chunk census_2560) (chunk census_2688))
      (join (chunk census_2816) (join (chunk census_2944) (chunk census_3072))))
    (join (join (chunk census_3200) (chunk census_3328))
      (join (chunk census_3456) (join (chunk census_3584) (chunk census_3712))))

private theorem group3 : Chunk 3840 1074 190721 :=
  join (join (join (chunk census_3840) (chunk census_3968))
      (join (chunk census_4096) (chunk census_4224)))
    (join (join (chunk census_4352) (chunk census_4480))
      (join (chunk census_4608) (join (chunk census_4736) (chunk census_4864))))

theorem counted : census 0 4914 = 836543 :=
  (join (join group0 group1) (join group2 group3)).checked

end ConductorDescent.NineMotion.Unequal
