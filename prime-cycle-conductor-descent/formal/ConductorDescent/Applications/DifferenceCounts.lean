module

public import ConductorDescent.Applications.DifferenceSets
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Counting the entries of a difference table

Each table position is counted once by its difference. With five
rows and four or five columns supported on at most nine or ten
residues, some difference occurs at least three times.
-/

public section

namespace ConductorDescent

variable {n : ℕ}

/-- The positions of one difference, with the order of endpoints retained. -/
@[expose]
def differenceFibre (S T : Finset (ZMod n)) (d : ZMod n) :
    Finset (ZMod n × ZMod n) := (S ×ˢ T).filter fun z => z.1 - z.2 = d

/-- The number of table positions carrying a given difference. -/
@[expose]
def differenceCount (S T : Finset (ZMod n)) (d : ZMod n) : ℕ :=
  (differenceFibre S T d).card

theorem mem_differenceFibre {S T : Finset (ZMod n)} {d : ZMod n}
    {z : ZMod n × ZMod n} :
    z ∈ differenceFibre S T d ↔ (z.1 ∈ S ∧ z.2 ∈ T) ∧ z.1 - z.2 = d := by
  rw [differenceFibre, Finset.mem_filter, Finset.mem_product]

variable {S T U : Finset (ZMod 29)} {d : ZMod 29}

theorem differenceCount_pos :
    0 < differenceCount S T d ↔ d ∈ differenceSet S T := by
  rw [differenceCount, Finset.card_pos]
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    obtain ⟨⟨hx, hy⟩, he⟩ := mem_differenceFibre.mp h
    exact mem_differenceSet.mpr ⟨y, hy, x, hx, he⟩
  · intro h
    obtain ⟨y, hy, x, hx, he⟩ := mem_differenceSet.mp h
    exact ⟨(x, y), mem_differenceFibre.mpr ⟨⟨hx, hy⟩, he⟩⟩

theorem differenceCount_total (h : differenceSet S T ⊆ U) :
    ∑ d ∈ U, differenceCount S T d = S.card * T.card := by
  unfold differenceCount differenceFibre
  rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem, Finset.card_product]
  exact fun z hz => h (Finset.mem_image_of_mem _ hz)

theorem three_positions (hs : S.card = 5) (ht : T.card = 4 ∨ T.card = 5)
    (hl : (differenceSet S T).card ≤ 5 + T.card) :
    ∃ d, 2 < differenceCount S T d := by
  by_contra! h
  have he := Finset.sum_le_card_nsmul (differenceSet S T) (differenceCount S T) 2
    (fun d _ => h d)
  rw [differenceCount_total (Finset.Subset.refl _), smul_eq_mul, hs] at he
  omega

end ConductorDescent
