module

public import ConductorDescent.Applications.CoverCommon
public import ConductorDescent.Applications.TripleMasks
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Reindexing the two directed tables

Use a common dilation and independent translations of the
upper and lower masks. In the complementary case the actual
lower mask must follow the translation on the differences.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

open Finset

variable {S T : Finset (ZMod 29)} {a : ZMod 29}

private theorem count (ha : a ≠ 0) (b c d : ZMod 29) (S T : Finset (ZMod 29)) :
    differenceCount (transform a b S) (transform a c T) (a * d + (b - c)) =
      differenceCount S T d := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  rw [column_count, column_count]
  symm
  have shift (u : ZMod 29) : a * u + b - (a * d + (b - c)) = a * (u - d) + c := by ring
  apply card_bij (fun i _ => a * i + b)
  · intro i hi
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_image_of_mem _ h₁,
      by rw [shift]; exact mem_image_of_mem _ h₂⟩
  · exact fun _ _ _ _ he => mul_left_cancel₀ ha (add_right_cancel he)
  intro i hi
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hi
  obtain ⟨u, hu, rfl⟩ := mem_image.mp h₁
  rw [shift] at h₂
  obtain ⟨v, hv, he⟩ := mem_image.mp h₂
  have hh : v = u - d := mul_left_cancel₀ ha (add_right_cancel he)
  exact ⟨u, mem_filter.mpr ⟨hu, hh ▸ hv⟩, rfl⟩

theorem Partner.reindex (h : Partner S T) (ha : a ≠ 0) (b c : ZMod 29) :
    Partner (transform a b S) (transform a c T) := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨U, V, hu, hv, hh⟩ := h
  refine ⟨transform a b U, transform a c V, (card_transform ha _ _).trans hu,
    by rw [card_transform ha]; exact hv, ?_⟩
  intro t
  let d := (t - (b - c)) / a
  have he : a * d + (b - c) = t := by rw [show d = _ from rfl, mul_div_cancel₀ _ ha, sub_add_cancel]
  rw [← he, count ha, count ha]
  exact hh d

theorem OptionAt.reindex (h : OptionAt S T) (ha : a ≠ 0) (b c : ZMod 29) :
    OptionAt (transform a b S) (transform a c T) := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  rcases h with hp | ⟨V, hv, he, hp⟩
  · exact Or.inl (hp.reindex ha b c)
  right
  refine ⟨transform a (b - c) V, ?_, by rw [card_transform ha, card_transform ha, he],
    hp.reindex ha _ _⟩
  rw [transform_table]
  intro i hi
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
  apply mem_compl.mpr
  intro hm
  obtain ⟨v, ht, hh⟩ := mem_image.mp hm
  obtain rfl : v = u := mul_left_cancel₀ ha (add_right_cancel hh)
  exact mem_compl.mp (hv hu) ht

end ConductorDescent.ThinProducts
