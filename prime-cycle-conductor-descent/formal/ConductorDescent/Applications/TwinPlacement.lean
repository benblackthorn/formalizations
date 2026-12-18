module

public import ConductorDescent.Applications.TwinDiagonal

/-!
# Weighted masks and their skew constraints

Separate the sites of weight one and weight two. The skew
against the ten-set is the linear equation used in the
trit search.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

open Triples

/-- The weighted mask for a union with repetitions. -/
@[expose]
def weight (S D : Part) (i : ZMod 29) : ZMod 5 := ink S i + 2 * ink D i

/-- Correlation against the weighted mask. -/
@[expose]
def pairing (L S D : Part) (t : ZMod 29) : ZMod 5 :=
  ∑ i, ink L i * weight S D (i + t)

/-- The three disjoint sets and the linear restrictions on their weights. -/
structure Placed (L S D : Part) : Prop where
  first : Disjoint L S
  second : Disjoint L D
  separate : Disjoint S D
  mass : S.card + 2 * D.card = 9
  skew : ∀ t, pairing L S D t = pairing L S D (-t)

variable {L S D : Part} {a w p : ℕ}

theorem Placed.trits (h : Placed L S D) (i : ZMod 29) : (weight S D i).val < 3 := by
  have he : i ∈ S → i ∉ D := fun hi => Finset.disjoint_left.mp h.separate hi
  simp only [weight, ink]
  split_ifs <;> first | decide | exact (he ‹_› ‹_›).elim

private theorem linear (h : Placed L S D) (t : ZMod 29) :
    ∑ i, (ink L (i + t) - ink L (i - t)) * weight S D i = 0 := by
  have he (s : ZMod 29) : (∑ i, ink L (i + s) * weight S D i) = pairing L S D (-s) := by
    rw [pairing, ← Equiv.sum_comp (Equiv.addRight s)
      (fun i => ink L i * weight S D (i + -s))]
    simp only [Equiv.coe_addRight, add_neg_cancel_right]
  simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_add_neg _ t, he, neg_neg, h.skew t, sub_self]

theorem Placed.solve (h : Placed (seed (a + p)) S D) (hp : p < w) :
    Satisfies w p 29 43 (matrix a w) (fun i => weight S D i) := by
  intro l hl
  rw [score, OddCatalog.sum_sites]
  by_cases h₁ : l < 29
  · apply Finset.sum_eq_zero
    intro i _
    rw [card_entry hp hl i.val_lt, entry, ite_eq_left h₁, ZMod.natCast_zmod_val]
    split
    · by_cases hi : i ∈ seed (a + p)
      · have hs := Finset.disjoint_left.mp h.first hi
        have hd := Finset.disjoint_left.mp h.second hi
        simp [weight, ink, hs, hd]
      simp [ink, hi]
    exact zero_mul _
  apply Eq.trans _ (linear h (↑(l - 29 + 1 : ℕ)))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [card_entry hp hl i.val_lt, entry, ite_eq_right h₁]
  simp only [ZMod.natCast_zmod_val]

end ConductorDescent.Twin
