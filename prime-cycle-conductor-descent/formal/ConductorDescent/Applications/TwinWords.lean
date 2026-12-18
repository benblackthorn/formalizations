module

public import ConductorDescent.Applications.TwinSkew
public import ConductorDescent.Applications.TripleCards
public import ConductorDescent.Applications.LinkedEquations

/-!
# Writing both rows in additive time

Read the first row in its given order. The right row is
read at the reflected sites. The order of the two factors
in a directed product changes exactly once.
-/

public section

namespace ConductorDescent.Twin

open Progression (Coeffs)

open Triples

/-- The same word written on additive time. -/
@[expose]
def word (u : ResidueWord) : Coeffs := fun i => u (Multiplicative.ofAdd i)

variable {u v : ResidueWord} {s : CyclicTime 29} {a b : ZMod 5}

theorem places_card (u : ResidueWord) (d : ZMod 5) :
    (places u d).card = (residueMask u d).card := by
  rw [places, residueMask, Finset.card_filter, Finset.card_filter, ← Multiplicative.ofAdd.sum_comp]

theorem reflected_card (s : CyclicTime 29) (u : ResidueWord) (d : ZMod 5) :
    (places (reflected s u) d).card = (residueMask u d).card := by
  rw [places_card, residueMask, residueMask, Finset.card_filter, Finset.card_filter]
  exact ((Equiv.inv (CyclicTime 29)).trans (Equiv.mulLeft s)).sum_comp
    (fun i => if u i = d then 1 else 0)

theorem apart (u : ResidueWord) (ha : a ≠ b) : Disjoint (places u a) (places u b) :=
  Finset.disjoint_left.mpr fun _ hx hy => ha ((mem_places.mp hx).symm.trans (mem_places.mp hy))

theorem word_cross (u v : ResidueWord) (t : ZMod 29) :
    cross u v (Multiplicative.ofAdd t) = corr (word u) (word v) t := by
  rw [cross, ← Multiplicative.ofAdd.sum_comp, corr]
  simp only [word, ofAdd_add]

theorem word_skew (u v : ResidueWord) (t : ZMod 29) :
    skew u v (Multiplicative.ofAdd t) = delta (word u) (word v) t := by
  rw [skew, word_cross, word_cross, delta]

theorem word_mask (u : ResidueWord) (d : ZMod 5) : word (mask u d) = ink (places u d) := by
  funext
  simp only [word, mask, ink, mem_places]

theorem word_reflected (s : CyclicTime 29) (u : ResidueWord) (d : ZMod 5) :
    word (reflected s (mask u d)) = ink (places (reflected s u) d) :=
  word_mask (reflected s u) d

theorem word_sub (u v : ResidueWord) : word (u - v) = word u - word v := rfl

theorem word_lower (u : ResidueWord) :
    word (lowerMask u) = ink (places u 0) + ink (places u 1) := by
  rw [← word_mask, ← word_mask]
  rfl

theorem word_upper (hv : ∀ i, v i ≠ 4) (s : CyclicTime 29) :
    word (reflected s (1 - lowerMask v)) =
      ink (places (reflected s v) 2) + ink (places (reflected s v) 3) := by
  funext i
  simp only [word, reflected, Pi.sub_apply, Pi.one_apply, lowerMask,
    Pi.add_apply, mask, ink, mem_places]
  exact (by decide : ∀ a : ZMod 5, a ≠ 4 → (1 : ZMod 5) -
    ((if a = 0 then 1 else 0) + if a = 1 then 1 else 0) =
    (if a = 2 then 1 else 0) + if a = 3 then 1 else 0) _ (hv _)

theorem complement (hu : ∀ i, u i ≠ 4) (a b : ZMod 5)
    (h : (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) :
    ink (places u a) = 1 - (ink (places u 1) + ink (places u 2)) - ink (places u b) := by
  funext i
  simp only [ink, mem_places, Pi.sub_apply, Pi.one_apply, Pi.add_apply]
  exact (by decide : ∀ a b : ZMod 5, (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) →
    ∀ x : ZMod 5, x ≠ 4 → (if x = a then (1 : ZMod 5) else 0) =
      1 - ((if x = 1 then 1 else 0) + if x = 2 then 1 else 0) -
        if x = b then 1 else 0) a b h _ (hu _)

end ConductorDescent.Twin
