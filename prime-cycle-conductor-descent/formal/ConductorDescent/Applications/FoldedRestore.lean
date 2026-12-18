module

public import ConductorDescent.Applications.FoldedLayout
import ConductorDescent.Applications.FoldedFixed

/-!
# Completeness of the two choices

The running counts rank the sites separately in each half.
The first choice remains readable at every copy made for the
second choice.
-/

public section

namespace ConductorDescent.Folded

open Triples OddCatalog

open Unequal (item anchor up down freeSites)
open DigitCheck (field_bound)

/-- Total number of restored masks in one check. -/
@[expose]
def count (w m j k : ℕ) := w * Solo.weightCard m j * Solo.weightCard m (k - j)

variable {a w p m j k : ℕ} {A P Q G : Part}

theorem restoration (hp : p < w) (hw : w ≤ width)
    (hw' : w * Solo.weightCard m j ≤ width)
    (he : item (a + p) = (A, P, Q)) (hf : Unequal.fixed.testBit (a + p) = true)
    (hn : (A ∪ P ∪ Q)ᶜ.card = 2 * m) (hs : G ⊆ (A ∪ P ∪ Q)ᶜ)
    (hg : G.card = k) (hl : (lower G).card = j) :
    ∃ t < count w m j k,
      read (repeated a w m j k anchor) t = A ∧
      read (merge (repeated a w m j k up) (together a w m j k)) t = P ∪ G ∧
      read (merge (repeated a w m j k down) (together a w m j k)) t = Q ∪ G := by
  obtain ⟨hz, hb⟩ := available he hf
  obtain ⟨h₁, h₂⟩ := equal_sides hz hb hn
  rw [item, Prod.mk.injEq, Prod.mk.injEq] at he
  have hr := Unequal.free_read hp a
  rw [he.1, he.2.1, he.2.2] at hr
  have hx := read_first (freeSites a w) p
  rw [hr] at hx
  obtain ⟨o, ho, ho'⟩ :=
    Unequal.choose_subset hp hw ((congrArg Finset.card hx).trans h₁) hl (by
      rw [hx]
      exact low_sub hs)
  have ht := field_bound hp ho
  have hy := read_repeat hp ho (secondHalf (freeSites a w))
  rw [read_second, hr] at hy
  have hu : (upper G).card = k - j := by
    have h := length G
    omega
  obtain ⟨d, hd, hd'⟩ :=
    Unequal.choose_subset ht hw' ((congrArg Finset.card hy).trans h₂) hu (by
      rw [hy]
      exact high_sub hs)
  let t := d * (w * Solo.weightCard m j) + (o * w + p)
  have hm : read (together a w m j k) t = G := by
    rw [together, read_merge]
    dsimp only [t]
    rw [read_repeat ht hd, ho', hd', halves]
  have hc (x : ℕ → ℕ) : read (repeated a w m j k x) t = read x (a + p) := by
    rw [repeated]
    dsimp only [t]
    rw [read_repeat ht hd, read_repeat hp ho, Unequal.cut_read hp]
  refine ⟨t, field_bound ht hd, (hc _).trans he.1, ?_, ?_⟩
  · rw [read_merge, hm, hc, he.2.1]
  rw [read_merge, hm, hc, he.2.2]

end ConductorDescent.Folded
