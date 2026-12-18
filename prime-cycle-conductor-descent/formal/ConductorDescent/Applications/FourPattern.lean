module

import ConductorDescent.Applications.FourQuad
public import ConductorDescent.Applications.TripleCards
import ConductorDescent.Applications.SkewTests

/-!
# The tests on two and four digits

Use a common nonzero multiplier and separate translations so
the first word takes values in {0, 1} and the second uses
{0, 1, 2, 3}. The first word contributes nothing to either
skew or to the bin at minus two.
-/

public section

namespace ConductorDescent.FourBlocks

open Triples

variable {u v : ResidueWord}

private theorem gap (hv : ∀ i, v i ≠ 4) (hw : 4 ≤ wordWidth v)
    (d : ZMod 5) (hd : d ≠ 4) : 0 < (places v d).card := by
  have he : occupiedResidues v = ({4} : Finset (ZMod 5))ᶜ := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      simpa using hv i
    rw [Finset.card_compl, Finset.card_singleton, ZMod.card]
    exact hw
  have hh : d ∈ occupiedResidues v := by rw [he]; simpa using hd
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hh
  exact Finset.card_pos.mpr ⟨x.toAdd, mem_places.mpr hx⟩

private theorem apart (v : ResidueWord) : Disjoint (places v 1) (places v 2) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  exact (by decide : (1 : ZMod 5) ≠ 2) ((mem_places.mp hi).symm.trans (mem_places.mp hj))

private theorem shape (hv : ∀ i, v i ≠ 4) (hw : 4 ≤ wordWidth v) (hc : Congruent v) :
    Shape (places v 1 ∪ places v 2) (places v 0) (places v 3) := by
  refine ⟨fun x => ?_, ?_, ⟨gap hv hw 0 (by decide), hc 0⟩,
    ⟨gap hv hw 3 (by decide), hc 3⟩⟩
  · simp only [Finset.mem_union, mem_places]
    exact (by decide : ∀ d : ZMod 5, d ≠ 4 →
      ((d = 1 ∨ d = 2) ∧ d ≠ 0 ∧ d ≠ 3) ∨ (¬(d = 1 ∨ d = 2) ∧ d = 0 ∧ d ≠ 3) ∨
      (¬(d = 1 ∨ d = 2) ∧ d ≠ 0 ∧ d = 3)) _ (hv _)
  have he : places v 1 ∪ places v 2 = (places v 0 ∪ places v 3)ᶜ := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_union, mem_places]
    exact (by decide : ∀ d : ZMod 5, d ≠ 4 →
      ((d = 1 ∨ d = 2) ↔ ¬(d = 0 ∨ d = 3))) _ (hv _)
  have h₀₃ : Disjoint (places v 0) (places v 3) := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    exact (by decide : (0 : ZMod 5) ≠ 3) ((mem_places.mp hi).symm.trans (mem_places.mp hj))
  have hh := congrArg Finset.card he
  rw [Finset.card_union_of_disjoint (apart v), Finset.card_compl,
    Finset.card_union_of_disjoint h₀₃, ZMod.card] at hh
  rw [Size, Finset.card_union_of_disjoint (apart v)]
  have := gap hv hw 1 (by decide)
  have h₁ := hc 1
  have h₂ := hc 2
  have h₀ := hc 0
  have h₃ := hc 3
  omega

private theorem short (hu : ∀ i, u i = 0 ∨ u i = 1) (t : CyclicTime 29) :
    skew (mask u 0) (mask u 3) t = 0 ∧ skew (mask u 1) (mask u 2) t = 0 ∧
      transitions u t (bin (-2)) = 0 := by
  have hz (i) : mask u 3 i = 0 ∧ mask u 2 i = 0 := by
    rcases hu i with h | h <;> rw [mask, mask, h] <;> decide
  have ht : transitions u t (bin (-2)) = 0 := by
    exact Finset.sum_eq_zero fun i _ =>
      (by decide : ∀ a b : ZMod 5, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
        bin (-2) a b = 0) _ _ (hu _) (hu _)
  simp only [skew, cross, (hz _).1, (hz _).2, mul_zero, zero_mul, Finset.sum_const_zero,
    sub_zero, ht, and_self]

private theorem directed : ∀ a b : ZMod 5, a ≠ 4 → b ≠ 4 →
    bin (-2) a b =
      (if a = 0 then 1 else 0) * (if b = 2 then 1 else 0) +
      (if a = 1 then 1 else 0) * (if b = 3 then 1 else 0) +
      (if a = 3 then 1 else 0) * (if b = 0 then 1 else 0) := by decide

theorem incompatible (hl : LagTests u v) (hu : ∀ i, u i = 0 ∨ u i = 1)
    (hv : ∀ i, v i ≠ 4) (hw : 4 ≤ wordWidth v) (hc : Congruent v) : False := by
  have hs : ∀ i, u i ≠ 4 := fun i =>
    (by decide : ∀ d : ZMod 5, d = 0 ∨ d = 1 → d ≠ 4) _ (hu i)
  apply no_quad (A := places v 0) (B := places v 1) (C := places v 2) (D := places v 3)
  refine ⟨shape hv hw hc, apart v, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · have h := hl.outer hs hv (Multiplicative.ofAdd t)
    rw [(short hu _).1, zero_add, skew, sub_eq_zero] at h
    rw [places_edge, places_edge, h]
  · have h := hl.inner hs hv (Multiplicative.ofAdd t)
    rw [(short hu _).2.1, zero_add, skew, sub_eq_zero] at h
    rw [places_edge, places_edge, h]
  have h : transitions u (Multiplicative.ofAdd t) (bin (-2)) +
      transitions v (Multiplicative.ofAdd t) (bin (-2)) = 0 :=
    hl.1 (fun x => if x = -2 then 1 else 0) (by decide) _
  rw [(short hu _).2.2, zero_add] at h
  rw [places_edge, places_edge, places_edge, cross, cross, cross,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun x _ => (directed _ _ (hv x) (hv _)).symm).trans h

end ConductorDescent.FourBlocks
