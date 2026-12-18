module

public import ConductorDescent.Applications.FourExclude
public import ConductorDescent.Applications.TripleShape
import Mathlib.Algebra.Field.ZMod

/-!
# Four nonempty masks cannot have the required vanishing

Combine the middle two masks. The ternary roster covers
the three resulting parts including their order. Pull the
whole partition back to a representative before applying
the two circulant checks.
-/

public section

namespace ConductorDescent.FourBlocks

open Triples

open OddCatalog

/-- A partition with symmetric outer and inner products and
zero directed sum at difference minus two. -/
structure Quad (A B C D : Part) : Prop where
  shape : Shape (B ∪ C) A D
  apart : Disjoint B C
  outer : Balanced A D
  inner : Balanced B C
  lag : ∀ t, edge A C t + edge B D t + edge D A t = 0

variable {A B C D : Part}

theorem Quad.solvable (h : Quad A B C D) : Solvable A D := by
  have hc : ink C = uniform 1 - (ink A + ink D) - ink B := by
    funext t
    have hs := h.shape.cover t
    simp only [Finset.mem_union] at hs
    rcases hs with ⟨hb | he, ha, hd⟩ | ⟨hm, ha, hd⟩ | ⟨hm, ha, hd⟩
    · simp [ink, uniform, hb, Finset.disjoint_left.mp h.apart hb, ha, hd]
    · simp [ink, uniform, he, Finset.disjoint_left.mp h.apart.symm he, ha, hd]
    · simp [ink, uniform, not_or.mp hm, ha, hd]
    simp [ink, uniform, not_or.mp hm, ha, hd]
  obtain ⟨c, he⟩ := equation hc (by rw [product_edge, product_edge]; exact funext h.outer)
    (by rw [product_edge, product_edge]; exact funext h.inner)
    (by simp only [product_edge]; exact funext h.lag)
  refine ⟨B, c, fun t ht hb => ?_, he⟩
  have hm : t ∈ B ∪ C := Finset.mem_union.mpr (.inl hb)
  rcases h.shape.cover t with hh | hh | hh
  · exact ht.elim hh.2.1 hh.2.2
  · exact hh.1 hm
  exact hh.1 hm

theorem Quad.pullback (h : Quad A B C D) {a : ZMod 29} (ha : a ≠ 0) (b : ZMod 29) :
    Quad (pull a b A) (pull a b B) (pull a b C) (pull a b D) := by
  have hs (S : Part) (ht : Size S) : Size (pull a b S) := by
    unfold Size
    rwa [pull_card ha]
  have hz : pull a b B ∪ pull a b C = pull a b (B ∪ C) := by
    ext t
    simp only [Finset.mem_union, pull_mem]
  constructor
  · rw [hz]
    refine ⟨fun t => ?_, hs _ h.shape.middle, hs _ h.shape.plus, hs _ h.shape.minus⟩
    simpa only [pull_mem] using h.shape.cover (a * t + b)
  · exact Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp h.apart (pull_mem.mp hx) (pull_mem.mp hy)
  · intro t
    rw [edge_pull ha, edge_pull ha, h.outer]
  · intro t
    rw [edge_pull ha, edge_pull ha, h.inner]
  intro t
  rw [edge_pull ha, edge_pull ha, edge_pull ha]
  exact h.lag _

theorem no_quad : ¬Quad A B C D := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  intro h
  obtain ⟨X, hx, hr, _, ha, hd⟩ := h.shape.record h.outer
  obtain ⟨a, b, Z, hz, hn, rfl⟩ := representation hx hr
  rw [← catalog_eq, Finset.mem_image] at hz
  obtain ⟨i, hi, rfl⟩ := hz
  rw [Finset.mem_range] at hi
  have hg := h.pullback (inv_ne_zero hn) (-(a⁻¹ * b))
  rw [← ha, ← hd, pick_reindex, pick_reindex, pull_twice, pull_twice,
    mul_inv_cancel₀ hn, mul_neg, mul_inv_cancel_left₀ hn, neg_add_cancel, pull_id, pull_id] at hg
  exact impossible hi (Finset.card_pos.mp hg.shape.plus.1) hg.solvable

end ConductorDescent.FourBlocks
