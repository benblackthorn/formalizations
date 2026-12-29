module

public import Cyc22RestLabels

/-! The exact sizes and intersections are preserved by the affine coordinate maps. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

private theorem count_three {x y z : F} (h : x ≠ y) (g : x ≠ z) (k : y ≠ z) :
    ({x,y,z} : Keys).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [h,g]),
    Finset.card_insert_of_notMem (by simp [k]), Finset.card_singleton]

theorem less_size : less.card = 3 := count_three (by decide) (by decide) (by decide)

theorem more_size : more.card = 6 := by
  have hd : Disjoint less ({2,3,6} : Keys) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [less, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> revert hj <;> decide
  rw [more, Finset.card_union_of_disjoint hd, less_size,
    count_three (x := 2) (y := 3) (z := 6) (by decide) (by decide) (by decide)]

theorem double_size : doubled.card = 2 := by
  have hn : (5 : F) ∉ ({-5} : Keys) := by
    rw [Finset.mem_singleton]
    decide
  rw [doubled, Finset.card_insert_of_notMem hn, Finset.card_singleton]

theorem extra_apart : Disjoint pole doubled := by
  rw [Finset.disjoint_left]
  intro i hi hj
  simp only [pole, doubled, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> revert hj <;> decide

theorem plus_size : plus.card = 5 := by
  have hp : pole.card = 3 := count_three (by decide) (by decide) (by decide)
  rw [plus, Finset.card_union_of_disjoint extra_apart, hp, double_size]

theorem shared (r : F) : r ∈ plus ∧ -r ∈ plus ↔ r ∈ doubled := by
  have hd (s : F) (hs : s ∈ doubled) : -s ∈ doubled := by
    simp only [doubled, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  constructor
  · rintro ⟨h, g⟩
    rcases Finset.mem_union.mp h with hp | he
    · rcases Finset.mem_union.mp g with hk | he
      · exfalso
        simp only [pole, Finset.mem_insert, Finset.mem_singleton] at hp hk
        rcases hp with rfl | rfl | rfl <;> revert hk <;> decide
      · simpa only [neg_neg] using hd _ he
    · exact he
  · exact fun h => ⟨Finset.mem_union_right _ h, Finset.mem_union_right _ (hd _ h)⟩

theorem row_meet (y m : F) :
    copy y m more ∩ copy y m less = copy y m less := by
  ext i
  rw [Finset.mem_inter]
  constructor
  · exact fun h => h.2
  intro hi
  refine ⟨?_, hi⟩
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
  exact into (Finset.mem_union_left _ hr)

theorem col_meet (k : F) {l : F} (hl : l ≠ 0) :
    copy k l plus ∩ copy k (-l) plus = copy k l doubled := by
  ext i
  rw [Finset.mem_inter]
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    have he : k+(-l)*(-r) ∈ copy k (-l) plus := by simpa using hy
    exact into ((shared r).mp ⟨hr, (copy_mem k (neg_ne_zero.mpr hl) _).mp he⟩)
  · intro hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hp, hd⟩ := (shared r).mpr hr
    exact ⟨into hp, Finset.mem_image.mpr ⟨-r, hd, by rw [neg_mul_neg]⟩⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed
