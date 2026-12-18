module

public import ConductorDescent.Applications.SharedChain
public import ConductorDescent.Applications.FoldedRestore

/-!
# Sign tests on the two kinds of interval

Ordinary intervals try every common subset. At a fixed signed
support the second test instead uses specified sizes on either
side of zero.
-/

public section

namespace ConductorDescent.SharedSigns

open DigitCheck

open Unequal (item Test)
open Folded (repeated together merge)
open Triples (read)
open Progression (Coeffs)

/-- Restore the common sites from the entire complement. -/
@[expose]
def standard (a w n k : ℕ) (c : List SignSearch.Block) :=
  accept (w * Solo.weightCard n k) (Unequal.base a w n k)
    (Unequal.restore a w n k Unequal.up) (Unequal.restore a w n k Unequal.down) c

/-- Restore the common sites from each half of the complement. -/
@[expose]
def oriented (a w m j k : ℕ) (c : List SignSearch.Block) :=
  let h := together a w m j k
  accept (Folded.count w m j k) (repeated a w m j k Unequal.anchor)
    (merge (repeated a w m j k Unequal.up) h)
    (merge (repeated a w m j k Unequal.down) h) c

variable {a w n m j k p r : ℕ} {A P Q G : Triples.Part} {u v : Coeffs}

theorem standard_excludes (hp : p < w) (hw : w ≤ OddCatalog.width)
    (he : item (a + p) = (A, P, Q)) (hf : (A ∪ P ∪ Q)ᶜ.card = n)
    (hs : G ⊆ (A ∪ P ∪ Q)ᶜ) (hg : G.card = k)
    (h : Test A (P ∪ G) (Q ∪ G) u v r) {c : List SignSearch.Block}
    (hc : standard a w n k c = true) : False := by
  rw [item, Prod.mk.injEq, Prod.mk.injEq] at he
  have hr := Unequal.free_read hp a
  rw [he.1, he.2.1, he.2.2] at hr
  obtain ⟨o, ho, hx⟩ :=
    Unequal.choose_common hp hw ((congrArg Finset.card hr).trans hf) hg (by rwa [hr])
  rw [standard] at hc
  refine excludes (u := u) (v := v) (n := r) (field_bound hp ho) ?_ hc
  rw [Unequal.base_read a hp ho, Unequal.restore_read a hp ho, Unequal.restore_read a hp ho,
    he.1, he.2.1, he.2.2, hx]
  exact h

theorem oriented_excludes (hp : p < w) (hw : w ≤ OddCatalog.width)
    (hw' : w * Solo.weightCard m j ≤ OddCatalog.width)
    (he : item (a + p) = (A, P, Q)) (hf : Unequal.fixed.testBit (a + p) = true)
    (hn : (A ∪ P ∪ Q)ᶜ.card = 2 * m) (hs : G ⊆ (A ∪ P ∪ Q)ᶜ)
    (hg : G.card = k) (hl : (Folded.lower G).card = j)
    (h : Test A (P ∪ G) (Q ∪ G) u v r) {c : List SignSearch.Block}
    (hc : oriented a w m j k c = true) : False := by
  obtain ⟨t, ht, ha, hx, hz⟩ := Folded.restoration hp hw hw' he hf hn hs hg hl
  rw [← ha, ← hx, ← hz] at h
  exact excludes ht h hc

end ConductorDescent.SharedSigns
