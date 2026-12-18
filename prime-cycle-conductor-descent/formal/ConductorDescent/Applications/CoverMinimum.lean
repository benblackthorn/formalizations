module

public import ConductorDescent.Applications.CoverComplement
public import ConductorDescent.Applications.ReflectedCounts
import ConductorDescent.Applications.CriticalProducts
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Both lengths must be at least nine

The direct comparison excludes a five-site factor. For a
four-site factor, total mass forces the other length to be a
multiple of five. Above ten, Cauchy–Davenport suffices. At
ten use the strict bound for a critical sumset.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

open Finset

variable {S T : Finset (ZMod 29)}

theorem Partner.reflect (h : Partner S T) :
    Partner (reflectedMask 0 T) (reflectedMask 0 S) := by
  obtain ⟨U, V, hu, hv, hh⟩ := h
  exact ⟨U, V, hu, hv, fun i => by rw [reflect_table]; exact hh i⟩

private theorem multiple (h : Partner S T) : 5 ∣ S.card * T.card := by
  obtain ⟨U, V, hu, _, hh⟩ := h
  have he := dvd_sum (s := Finset.univ) (fun i _ => hh i)
  rw [sum_add_distrib, differenceCount_total (subset_univ _),
    differenceCount_total (subset_univ _), hu] at he
  omega

private theorem four (hs : S.card = 4) (ht : Length T.card) : ¬Partner S T := by
  intro h
  have h₁ := multiple h
  rw [hs] at h₁
  have h₂ : 10 ≤ T.card := by
    unfold Length at ht
    by_contra! hh
    have he : T.card = 5 := by omega
    exact no_partner ((reflected_size _ _).trans he)
      (by rw [reflected_size, hs]; unfold Length; decide) h.reflect
  obtain ⟨U, V, hu, hv, hh⟩ := h
  have h₃ (d) : 5 ∣ differenceCount S T d + differenceCount U V d := by
    rw [add_comm]
    exact hh d
  have h₄ := pooled_mass h₃
  have h₅ := (difference_lower (show 1 ≤ S.card by omega)
    (show 1 ≤ T.card by omega)).trans (card_le_card
      (show differenceSet S T ⊆ differenceSet S T ∪ differenceSet U V from subset_union_left))
  rw [hs, hu] at h₄
  unfold Length at ht
  have hc := critical_products (by omega : 2 ≤ S.card) (by omega : 2 ≤ T.card) (by omega) h₃
  rw [hs, hu] at hc
  omega

theorem Partner.lower (h : Partner S T) (hs : Length S.card) (ht : Length T.card) :
    9 ≤ S.card := by
  by_contra! hh
  rcases (show S.card = 4 ∨ S.card = 5 by unfold Length at hs; omega) with he | he
  · exact four he ht h
  exact no_partner he ht h

end ConductorDescent.ThinProducts
