module

public import ConductorDescent.Applications.SparseResult
public import ConductorDescent.Applications.SparseSearch
public import ConductorDescent.Applications.UnequalWindow

/-!
# Excluding a range of signed differences

For each signed difference try all common subsets of the prescribed
size. The columns provide an independently tested row
combination at every restored position.
-/

public section

namespace ConductorDescent.SparseRows

open DigitCheck

open Triples
open Progression (Coeffs)
open Unequal (base restore up Test item)

/-- Check all proposed combinations in a range of signed differences. -/
@[expose]
def check (a w n k : ℕ) (c : List (List Nat)) : Bool :=
  let q := w * Solo.weightCard n k
  let A := base a w n k
  let X := restore a w n k up
  let Z := restore a w n k Unequal.down
  scan q (row q A X Z (readColumn c)) 59 0 == 0

/-- A certified range. -/
@[expose]
def Closed (a w n k : ℕ) : Prop :=
  w ≤ OddCatalog.width ∧ ∃ c, check a w n k c = true

variable {a w p n k r : ℕ} {A P Q G : Part} {u v : Coeffs}

theorem Closed.excludes (ht : Closed a w n k) (hp : p < w)
    (he : item (a + p) = (A, P, Q)) (hf : (A ∪ P ∪ Q)ᶜ.card = n)
    (hs : G ⊆ (A ∪ P ∪ Q)ᶜ) (hg : G.card = k) (h : Test A (P ∪ G) (Q ∪ G) u v r) :
    False := by
  obtain ⟨hw, c, hc⟩ := ht
  rw [item, Prod.mk.injEq, Prod.mk.injEq] at he
  have hr := Unequal.free_read hp a
  rw [he.1, he.2.1, he.2.2] at hr
  obtain ⟨o, ho, hx⟩ :=
    Unequal.choose_common hp hw ((congrArg Finset.card hr).trans hf) hg (by rwa [hr])
  have ht : Test (read (base a w n k) (o * w + p))
      (read (restore a w n k up) (o * w + p))
      (read (restore a w n k Unequal.down) (o * w + p)) u v r := by
    rw [Unequal.base_read a hp ho, Unequal.restore_read a hp ho, Unequal.restore_read a hp ho,
      he.1, he.2.1, he.2.2, hx]
    exact h
  have hz := zero_attained (field_bound hp ho) ht (readColumn c)
  rw [check, beq_iff_eq] at hc
  rw [hc, Nat.zero_testBit] at hz
  contradiction

end ConductorDescent.SparseRows
