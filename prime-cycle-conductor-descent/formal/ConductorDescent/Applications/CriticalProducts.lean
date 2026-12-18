module

public import ConductorDescent.Applications.DifferenceCounts
import ConductorDescent.Applications.CriticalInterval
import ConductorDescent.Applications.TableCentres
import ConductorDescent.Applications.UniqueCorner

/-!
# A strict bound on the mass of two products

If a table has side lengths a and b with a+b at most sixteen,
a pooled mass of 5(a+b−1) can no longer suffice. Equality in
Cauchy–Davenport puts all differences in a short interval and
a point at its end would have pooled multiplicity one or two.
-/

public section

namespace ConductorDescent

open scoped Pointwise

variable {S T U V : Finset (ZMod 29)}

private theorem difference_sum (S T : Finset (ZMod 29)) : differenceSet S T = S + (-T) := by
  ext d
  rw [mem_differenceSet, Finset.mem_add]
  constructor
  · rintro ⟨y, hy, x, hx, rfl⟩
    exact ⟨x, hx, -y, Finset.neg_mem_neg hy, (sub_eq_add_neg x y).symm⟩
  rintro ⟨x, hx, z, hz, rfl⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.mp hz
  exact ⟨y, hy, x, hx, sub_eq_add_neg _ _⟩

theorem difference_lower (hs : 1 ≤ S.card) (ht : 1 ≤ T.card) :
    min 29 (S.card + T.card - 1) ≤ (differenceSet S T).card := by
  rw [difference_sum]
  simpa only [Finset.card_neg] using ZMod.cauchy_davenport
    (show Nat.Prime 29 by decide) (Finset.card_pos.mp hs)
    (Finset.card_pos.mp (show 0 < (-T).card by rwa [Finset.card_neg]))

theorem critical_products (hs : 2 ≤ S.card) (ht : 2 ≤ T.card) (hl : S.card + T.card ≤ 16)
    (h : ∀ d, 5 ∣ differenceCount S T d + differenceCount U V d) :
    (S.card + T.card - 1) * 5 < S.card * T.card + U.card * V.card := by
  by_contra! hm
  have h₁ := (pooled_mass h).trans hm
  have h₂ := difference_lower (S := S) (T := T) (by omega) (by omega)
  rw [min_eq_right (by omega)] at h₂
  have h₃ := Finset.card_le_card
    (show differenceSet S T ⊆ differenceSet S T ∪ differenceSet U V from Finset.subset_union_left)
  have he : differenceSet S T ∪ differenceSet U V = differenceSet S T :=
    (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).symm
  have ha : DifferenceTests.InArc (differenceSet S T) := by
    have hx : (differenceSet S T).card = S.card + T.card - 1 := by omega
    rw [difference_sum] at hx ⊢
    obtain ⟨a, b, hn, hi⟩ := Davenport.critical_interval (p := 29) (by decide) hs
      (show 2 ≤ (-T).card by rwa [Finset.card_neg]) (by rw [Finset.card_neg, hx])
    refine ⟨a, b, hn, fun x hx' => ?_⟩
    have := hi x hx'
    omega
  obtain ⟨d, hd, hc⟩ := sparse_corner ha (Finset.card_pos.mp (by omega))
  have := hc S T (Finset.Subset.refl _)
  have := hc U V (Finset.union_eq_left.mp he)
  have := differenceCount_pos.mpr hd
  have := h d
  omega

end ConductorDescent
