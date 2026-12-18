module

public import ConductorDescent.Applications.UnequalRestore
public import ConductorDescent.Applications.UnequalSolution
public import ConductorDescent.Applications.UnequalLookup

/-!
# Reading all three masks after restoration

The first mask repeats the anchor. The other two add
the same selected common sites to their disjoint signs.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

open Triples
open Progression (Coeffs)

variable {a w p o n k r d : ℕ} {A P Q G : Part} {u v : Coeffs}

theorem base_read (a : ℕ) (hp : p < w) (ho : o < Solo.weightCard n k) :
    read (base a w n k) (o * w + p) = read anchor (a + p) := by
  rw [← cut_read hp a anchor]
  ext i
  rw [mem_read, mem_read, base, OddCatalog.small_eq, repeat_bit hp ho]

theorem restore_read (a : ℕ) (hp : p < w) (ho : o < Solo.weightCard n k)
    (f : ℕ → ℕ) : read (restore a w n k f) (o * w + p) =
    read f (a + p) ∪ read (common a w n k) (o * w + p) := by
  rw [← cut_read hp a f]
  ext i
  rw [mem_read, Finset.mem_union, mem_read, mem_read, restore, OddCatalog.small_eq,
    Nat.testBit_or, Bool.or_eq_true, repeat_bit hp ho]

theorem no_window (ht : trial a w n k r d = true) (hp : p < w) (hw : w ≤ OddCatalog.width)
    (he : item (a + p) = (A, P, Q)) (hf : (A ∪ P ∪ Q)ᶜ.card = n)
    (hs : G ⊆ (A ∪ P ∪ Q)ᶜ) (hg : G.card = k) (h : Test A (P ∪ G) (Q ∪ G) u v r) :
    False := by
  rw [item, Prod.mk.injEq, Prod.mk.injEq] at he
  have hr := free_read hp a
  rw [he.1, he.2.1, he.2.2] at hr
  obtain ⟨o, ho, hx⟩ :=
    choose_common hp hw ((congrArg Finset.card hr).trans hf) hg (by rwa [hr])
  rw [trial] at ht
  refine Test.reject (u := u) (v := v) ?_ (field_bound hp ho) ht
  rw [base_read a hp ho, restore_read a hp ho, restore_read a hp ho,
    he.1, he.2.1, he.2.2, hx]
  exact h

end ConductorDescent.Unequal
