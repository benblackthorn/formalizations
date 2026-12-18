module

public import ConductorDescent.Applications.TableCentres

/-!
# At most one exceptional position

A position missing from the partial fibres of the second table
has five representations in the first whenever it occurs there.
Two such positions would give distinct reflection centres.
If the second support reaches the pooled bound, there is
no space even for one exceptional position.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

open Finset

/-- Support after discarding full fibres. -/
@[expose]
def interior (U V : Finset (ZMod 29)) : Finset (ZMod 29) :=
  (differenceSet U V).filter fun i => differenceCount U V i ≠ 5

/-- A small opposite table with all pooled entries divisible by five. -/
@[expose]
def Partner (U V : Finset (ZMod 29)) : Prop :=
  ∃ S T, S.card = 5 ∧ (T.card = 4 ∨ T.card = 5) ∧
    ∀ i, 5 ∣ differenceCount S T i + differenceCount U V i

variable {S T U V : Finset (ZMod 29)}

theorem Partner.size (h : Partner U V) (hu : U.card = 5) :
    (differenceSet U V).card ≤ 5 + V.card := by
  obtain ⟨S, T, hs, ht, hp⟩ := h
  refine (card_le_card subset_union_right).trans ((union_size hs hu hp).trans ?_)
  omega

theorem exceptions (hs : S.card = 5) (ht : T.card = 4 ∨ T.card = 5)
    (hu : U.card = 5) (hv : V.card ≤ 20)
    (h : ∀ d, 5 ∣ differenceCount S T d + differenceCount U V d) :
    (differenceSet S T \ interior U V).card ≤ 1 := by
  have hs' := five_differences hs ht
  have htop := (card_le_card subset_union_left).trans (union_size hs hu h)
  have hc (i) (hi : i ∈ differenceSet S T \ interior U V) :
      ∀ x ∈ differenceSet S T, i + i - x ∈ differenceSet S T := by
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hi
    have hp := differenceCount_pos.mpr hm
    apply reflected_differences hs.le (by omega)
    have := h i
    by_contra! hh
    exact hn (mem_filter.mpr ⟨differenceCount_pos.mp (by omega), by omega⟩)
  exact card_le_one.mpr (fun i hi j hj =>
    unique_centre (by omega) (by omega) (hc _ hi) (hc _ hj))

theorem saturated (hs : S.card = 5) (ht : T.card = 4 ∨ T.card = 5)
    (hu : U.card = 5) (hc : V.card + 5 ≤ (differenceSet U V).card)
    (h : ∀ d, 5 ∣ differenceCount S T d + differenceCount U V d) :
    differenceSet S T ⊆ interior U V := by
  have hl := union_size hs hu h
  have he := eq_of_subset_of_card_le subset_union_right (by omega :
    (differenceSet S T ∪ differenceSet U V).card ≤ (differenceSet U V).card)
  have hh : differenceSet S T ⊆ differenceSet U V := by
    rw [he]
    exact subset_union_left
  intro d hd
  refine mem_filter.mpr ⟨hh hd, ?_⟩
  intro hz
  have hl (i) (hi : i ∈ differenceSet U V) :
      5 + (if i = d then 5 else 0) ≤ differenceCount S T i + differenceCount U V i := by
    have := h i
    have := differenceCount_pos.mpr hi
    split
    · subst i
      have := differenceCount_pos.mpr hd
      omega
    omega
  have ht' := sum_le_sum hl
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq',
    ite_eq_left (hh hd), differenceCount_total hh, differenceCount_total (Subset.refl _),
    hs, hu] at ht'
  omega

end ConductorDescent.ThinProducts
