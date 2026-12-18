module

public import ConductorDescent.Applications.ReflectionCentre

/-!
# The common part of two difference supports

Suppose the pooled counts are divisible by five and the union of the
two difference sets has at most ten elements. In a five-by-four or
five-by-five table, a difference absent from the other table has a full
fibre. It is the unique centre of reflection of the common part.
-/

public section

namespace ConductorDescent

variable {S T U V : Finset (ZMod 29)}

theorem five_differences (hs : S.card = 5) (ht : T.card = 4 ∨ T.card = 5) :
    5 ≤ (differenceSet S T).card := by
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  rw [← hs]
  exact Finset.card_le_card_of_injOn (fun x => x - y)
    (fun x hx => mem_differenceSet.mpr ⟨y, hy, x, hx, rfl⟩)
    (fun _ _ _ _ he => sub_left_injective he)

theorem pooled_mass (h : ∀ d, 5 ∣ differenceCount S T d + differenceCount U V d) :
    (differenceSet S T ∪ differenceSet U V).card * 5 ≤ S.card * T.card + U.card * V.card := by
  let D := differenceSet S T ∪ differenceSet U V
  have hc (d : ZMod 29) (hd : d ∈ D) : 5 ≤ differenceCount S T d + differenceCount U V d := by
    apply Nat.le_of_dvd _ (h d)
    rcases Finset.mem_union.mp hd with hd | hd
    · have := differenceCount_pos.mpr hd
      omega
    · have := differenceCount_pos.mpr hd
      omega
  have he := Finset.sum_le_sum hc
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib,
    differenceCount_total (show differenceSet S T ⊆ D from Finset.subset_union_left),
    differenceCount_total (show differenceSet U V ⊆ D from Finset.subset_union_right)] at he
  exact he

theorem union_size (hs : S.card = 5) (hu : U.card = 5)
    (h : ∀ d, 5 ∣ differenceCount S T d + differenceCount U V d) :
    (differenceSet S T ∪ differenceSet U V).card ≤ T.card + V.card := by
  have he := pooled_mass h
  rw [hs, hu] at he
  omega

/-- An exclusive point would be a centre of the common part. -/
theorem common_centre (hs : S.card = 5) (ht : T.card = 4 ∨ T.card = 5)
    (hl : (differenceSet S T ∪ differenceSet U V).card ≤ 10)
    (h : ∀ d, 5 ∣ differenceCount S T d + differenceCount U V d)
    {a : ZMod 29} (ha : a ∈ differenceSet S T) (ha' : a ∉ differenceSet U V) :
    let F := differenceSet S T ∩ differenceSet U V
    0 < F.card ∧ F.card < 29 ∧ ∀ x ∈ F, a + a - x ∈ F := by
  let D := differenceSet S T
  let E := differenceSet U V
  have hd : 5 ≤ D.card := five_differences hs ht
  have hu : D.card ≤ 10 := (Finset.card_le_card Finset.subset_union_left).trans hl
  have hr (d : ZMod 29) (h₁ : d ∈ D) (h₂ : d ∉ E) : ∀ x ∈ D, d + d - x ∈ D := by
    have he : differenceCount U V d = 0 :=
      Nat.eq_zero_of_not_pos (fun hn => h₂ (differenceCount_pos.mp hn))
    have hv := h d
    rw [he, add_zero] at hv
    exact reflected_differences hs.le (by omega) (Nat.le_of_dvd (differenceCount_pos.mpr h₁) hv)
  have hh := hr a ha ha'
  have he : D ∩ E = D.erase a := by
    ext x
    rw [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨fun h => ha' (h ▸ hy), hx⟩
    rintro ⟨hn, hx⟩
    exact ⟨hx, by_contra fun hy => hn
      (unique_centre (by omega) (by omega) (hr x hx hy) hh)⟩
  change 0 < (D ∩ E).card ∧ (D ∩ E).card < 29 ∧ _
  have hcard := Finset.card_erase_of_mem (show a ∈ D from ha)
  rw [he]
  refine ⟨by omega, by omega, ?_⟩
  intro x hx
  obtain ⟨hx, hx'⟩ := Finset.mem_erase.mp hx
  apply Finset.mem_erase.mpr
  exact ⟨fun he => hx (sub_right_injective (he.trans (add_sub_cancel_right a a).symm)),
    hh x hx'⟩

end ConductorDescent
