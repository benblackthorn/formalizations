module

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Prod
public import Mathlib.RingTheory.Valuation.ValuationRing

public section

/-! A least nonzero ordered two-column minor with respect to divisibility. All comparisons take
place in the integral coefficient ring. The pivot uses two original row labels, not a
permutation or a quotient of labels. No coordinate divisions or plane saturation. -/

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- Two-by-two determinant using the two selected column entries. -/
@[expose] def c22LiteralTwoColumnMinor {A ι : Type*} [CommRing A]
    (x y : ι → A) (i j : ι) : A :=
  x i * y j - y i * x j

private theorem c22_exists_finite_divisor_least {A ι : Type*}
    [CommRing A] [IsDomain A] [ValuationRing A] (f : ι → A) (S : Finset ι) :
    S.Nonempty → ∃ p ∈ S, ∀ t ∈ S, f p ∣ f t := by
  classical
  refine Finset.induction_on
    (motive := fun T : Finset ι => T.Nonempty → ∃ p ∈ T, ∀ t ∈ T, f p ∣ f t) S ?_ ?_
  · simp
  · intro a T _ha ih _hne
    by_cases hT : T.Nonempty
    · obtain ⟨p, hp, hmin⟩ := ih hT
      rcases ValuationRing.dvd_total (f a) (f p) with hap | hpa
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact dvd_refl _
        · exact dvd_trans hap (hmin t ht)
      · refine ⟨p, Finset.mem_insert_of_mem hp, ?_⟩
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact hpa
        · exact hmin t ht
    · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact dvd_refl _
      · exact (hT ⟨t, ht⟩).elim

/-- If some ordered two-row minor is nonzero, one of the original
ordered pairs is distinct, has nonzero minor, and divides every minor,
including zero minors. No ordering on the labels is assumed. -/
theorem c22_exists_literalTwoColumnDivisorPivot {A ι : Type*}
    [CommRing A] [IsDomain A] [ValuationRing A] [Fintype ι] (x y : ι → A)
    (hNonzero : ∃ i j : ι, c22LiteralTwoColumnMinor x y i j ≠ 0) :
    ∃ i j : ι, i ≠ j ∧ c22LiteralTwoColumnMinor x y i j ≠ 0 ∧
      ∀ l m : ι, c22LiteralTwoColumnMinor x y i j ∣ c22LiteralTwoColumnMinor x y l m := by
  classical
  obtain ⟨i₀, j₀, h₀⟩ := hNonzero
  let minor : ι × ι → A := fun p => c22LiteralTwoColumnMinor x y p.1 p.2
  have hPairs : (Finset.univ : Finset (ι × ι)).Nonempty :=
    ⟨(i₀, j₀), Finset.mem_univ _⟩
  obtain ⟨⟨i, j⟩, _hp, hDiv⟩ := c22_exists_finite_divisor_least minor Finset.univ hPairs
  have hPivot : c22LiteralTwoColumnMinor x y i j ≠ 0 := by
    intro hZero
    obtain ⟨u, hu⟩ := hDiv (i₀, j₀) (Finset.mem_univ _)
    change c22LiteralTwoColumnMinor x y i₀ j₀ = c22LiteralTwoColumnMinor x y i j * u at hu
    rw [hZero, zero_mul] at hu
    exact h₀ hu
  refine ⟨i, j, ?_, hPivot, ?_⟩
  · intro hij
    subst j
    exact hPivot (by simp [c22LiteralTwoColumnMinor, mul_comm])
  · intro l m
    exact hDiv (l, m) (Finset.mem_univ _)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
