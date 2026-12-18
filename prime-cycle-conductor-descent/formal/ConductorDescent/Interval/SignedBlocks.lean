module

public import ConductorDescent.Interval.SignedShort
public import ConductorDescent.SmallNorm.CycleLengths
public import ConductorDescent.Interval.StrictAdjustment
import ConductorDescent.Interval.AssemblyBags

/-!
# The signed triples at sixteen and eighteen

Removing the long cycle alternative leaves five as the first length.
The sign and the cardinality determine the other two.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary SmallNorm Strict
open scoped Classical

universe u

variable {m k p q r : ℕ} {G : Type u} [Fintype G] {A : G → ℂ}
  {a : G → Fin p} {X : Multiset ℂ}

/-- A triple with its marked occurrence removed. -/
@[expose]
def Negative (k q r : ℕ) (A : G → ℂ) : Prop := Three k 5 q r ({1} + rowBag A)

/-- A triple together with a marked singleton. -/
@[expose]
def Positive (k q r : ℕ) (A : G → ℂ) : Prop :=
  ∃ X, rowBag A = {1} + X ∧ Three k 5 q r X

/-- The signed alternatives at order sixteen. -/
@[expose]
def Sixteen (k : ℕ) (A : G → ℂ) : Prop := Negative k 5 7 A ∨ Positive k 5 5 A

/-- The signed alternatives at order eighteen. -/
@[expose]
def Eighteen (k : ℕ) (A : G → ℂ) : Prop := Negative k 7 7 A ∨ Positive k 5 7 A

theorem negative (h : Adjusted A X) (cy : Three k 5 q r X)
    (len : X.card = Fintype.card G + 1) : Negative k q r A := by
  rw [(h.minus len).2,Assembly.completed,← Multiset.singleton_add] at cy
  exact cy

theorem positive (h : Adjusted A X) (cy : Three k 5 q r X)
    (len : X.card + 1 = Fintype.card G) : Positive k q r A :=
  ⟨_,(h.plus len).2,cy⟩

theorem sixteen (n : Fintype.card G = 16) (h : Adjusted A X) (cy : Three k 5 q r X)
    (l : q = 5 ∨ q = 7) (u : r = 5 ∨ r = 7) (sort : q ≤ r)
    (len : 5 + q + r = X.card) : Sixteen k A := by
  have := h.size
  obtain rfl : q = 5 := by omega
  rcases u with rfl | rfl
  · exact .inr (positive h cy (by omega))
  exact .inl (negative h cy (by omega))

theorem eighteen (n : Fintype.card G = 18) (h : Adjusted A X) (cy : Three k 5 q r X)
    (l : q = 5 ∨ q = 7) (u : r = 5 ∨ r = 7) (sort : q ≤ r)
    (len : 5 + q + r = X.card) : Eighteen k A := by
  have := h.size
  obtain rfl : r = 7 := by omega
  rcases l with rfl | rfl
  · exact .inr (positive h cy (by omega))
  exact .inl (negative h cy (by omega))

variable [NeZero p]

theorem Reads.marked (h : Reads m A a) (z : ℂ) (hz : z ∈ {1} + rowBag A) :
    (z ^ m) ^ p = 1 := by
  rcases Multiset.mem_add.mp hz with one | mem
  · rw [Multiset.mem_singleton.mp one,one_pow,one_pow]
  exact h.row mem

theorem Reads.marked_count (h : Reads m A a) (i : Fin p) :
    powerCount m (value i) ({1} + rowBag A) =
      (if i = 0 then 1 else 0) + (Digits.sites a i).card := by
  rw [powerCount_add,h.count]
  simp only [powerCount,Multiset.map_singleton,one_pow,Multiset.count_singleton,
    eq_comm (a := value i) (b := 1),value_one]

theorem Reads.extra (h : Reads m A a) (eq : rowBag A = {1} + X)
    (z : ℂ) (hz : z ∈ X) : (z ^ m) ^ p = 1 :=
  h.row (by rw [eq]; exact Multiset.mem_add.mpr (.inr hz))

theorem Reads.extra_count (h : Reads m A a) (eq : rowBag A = {1} + X) (i : Fin p) :
    (Digits.sites a i).card = (if i = 0 then 1 else 0) + powerCount m (value i) X := by
  rw [← h.count,eq,powerCount_add]
  simp only [powerCount,Multiset.map_singleton,one_pow,Multiset.count_singleton,
    eq_comm (a := value i) (b := 1),value_one]

end ConductorDescent.Interval.SignedEven
