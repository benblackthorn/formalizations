module

public import ConductorDescent.Applications.TripleColumns
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# Skew equations on a ternary partition

Fix one part S. The other two parts carry signs. The
coefficient of the sign at i is the difference of the S
indicators at i+t and i−t. These equations are linear in
the unknown signs.
-/

public section

namespace ConductorDescent.Triples

open OddCatalog

/-- Field-valued indicator. -/
@[expose]
def ink (S : Part) (x : ZMod 29) : ZMod 5 := if x ∈ S then 1 else 0

/-- Directed lag count in the field. -/
@[expose]
def edge (S T : Part) (t : ZMod 29) : ZMod 5 :=
  ∑ x, ink S x * ink T (x + t)

/-- The two directed counts agree modulo five at every lag. -/
@[expose]
def Balanced (S T : Part) : Prop := ∀ t, edge S T t = edge T S t

/-- Permissible sizes of a second part when k is the smallest size. -/
@[expose]
def Fits (k l : ℕ) : Prop :=
  (k = 4 ∧ (l = 5 ∨ l = 10 ∨ l = 15 ∨ l = 20)) ∨
  (k = 5 ∧ (l = 5 ∨ l = 9 ∨ l = 10 ∨ l = 14 ∨ l = 15 ∨ l = 19)) ∨
  (k = 9 ∧ l = 10)

/-- A pair of parts subject to the skew constraint. -/
structure Admits (S T : Part) : Prop where
  sizes : Fits S.card T.card
  disjoint : Disjoint S T
  balance : Balanced S T

/-- For disjoint parts, put zero on S, minus one on T, and one elsewhere. -/
@[expose]
def signed (S T : Part) (x : ZMod 29) : ZMod 5 :=
  1 - ink S x - 2 * ink T x

variable {S T : Part} {x : ZMod 29}

theorem edge_neg (S T : Part) (t : ZMod 29) : edge S T (-t) = edge T S t := by
  unfold edge
  rw [← Equiv.sum_comp (Equiv.addRight t) (fun x => ink S x * ink T (x + -t))]
  simp only [Equiv.coe_addRight, add_neg_cancel_right]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem edge_pull {a : ZMod 29} (ha : a ≠ 0) (b : ZMod 29) (S T : Part) (t : ZMod 29) :
    edge (pull a b S) (pull a b T) t = edge S T (a * t) := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  let e := (Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)
  rw [edge, edge, ← e.sum_comp (fun x => ink S x * ink T (x + a * t))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : e i = a * i + b := rfl
  simp only [ink, pull_mem, he, mul_add, add_right_comm (a * i) (a * t) b]

theorem Admits.pullback (h : Admits S T) {a : ZMod 29} (ha : a ≠ 0) (b : ZMod 29) :
    Admits (pull a b S) (pull a b T) := by
  constructor
  · rw [pull_card ha, pull_card ha]
    exact h.sizes
  · exact Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp h.disjoint (pull_mem.mp hx) (pull_mem.mp hy)
  intro t
  rw [edge_pull ha, edge_pull ha, h.balance]

theorem Admits.sign (h : Admits S T) (x : ZMod 29) :
    signed S T x = if x ∈ S then 0 else if x ∈ T then -1 else 1 := by
  by_cases hs : x ∈ S
  · have ht := Finset.disjoint_left.mp h.disjoint hs
    simp [signed, ink, hs, ht]
  by_cases ht : x ∈ T <;> simp [signed, ink, hs, ht]
  decide

private theorem signed_sum (S T : Part) (t : ZMod 29) :
    (∑ x, ink S (x + t) * signed S T x) =
      ∑ x, ink S x - edge S S t - 2 * edge T S t := by
  have hs := Equiv.sum_comp (Equiv.addRight t) (ink S)
  simp only [Equiv.coe_addRight] at hs
  simp only [mul_comm (ink S (_ + t)) (signed _ _ _)]
  simp only [signed, sub_mul, one_mul, Finset.sum_sub_distrib, hs, mul_assoc, ← Finset.mul_sum,
    edge]

theorem Admits.linear (h : Admits S T) (t : ZMod 29) :
    ∑ x, (ink S (x + t) - ink S (x + -t)) * signed S T x = 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib, signed_sum, edge_neg, h.balance t, sub_self]

end ConductorDescent.Triples
