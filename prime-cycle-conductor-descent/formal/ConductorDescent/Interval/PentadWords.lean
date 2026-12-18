module

import ConductorDescent.Interval.FiveColumns
public import ConductorDescent.Interval.PentadBasic
public import ConductorDescent.Interval.EvenLifts
import Mathlib.Algebra.BigOperators.Fin

/-!
# Four seven-cycles at a lag

Removing the corrections leaves two differences of each nonzero
kind and a multiple of seven in every slot. Telescoping the two
rows determines the first moment modulo five.
-/

public section

namespace ConductorDescent.Interval.Pentad

open Digits Finset

universe u

variable {G : Type u} [Fintype G] {A B : G → Fin 5}

/-- The multiplicities of the labels of one row. -/
@[expose]
def inventory (A : G → Fin 5) : Row := Row.ofFn fun i => (sites A i).card

/-- The two possible signs of a row. -/
@[expose]
def Inventory (A : G → Fin 5) : Prop :=
  (∃ i j, inventory A = Row.negative i j) ∨ (∃ i, inventory A = Row.positive i)

variable [Group G]

/-- The pooled fifth differences at a right lag. -/
@[expose]
def columnRow (A B : G → Fin 5) (t : G) : Row :=
  Row.ofFn fun i => column A t i + column B t i

/-- The fifth-label residues at every nonidentity lag. -/
@[expose]
def Rule (A B : G → Fin 5) : Prop :=
  ∀ t : G, t ≠ 1 → ∀ i : Fin 5, (columnRow A B t).get i % 7 = if i = 0 then 0 else 2

theorem get_columnRow (A B : G → Fin 5) (t : G) (i : Fin 5) :
    (columnRow A B t).get i = column A t i + column B t i := Row.get_ofFn _ _

private theorem enumerate (a b c d e : ℕ)
    (h : a+b+c+d+e = 4)
    (z : (7*a) • (0 : Fin 5) + (2+7*b) • (1 : Fin 5) + (2+7*c) • (2 : Fin 5) +
      (2+7*d) • (3 : Fin 5) + (2+7*e) • (4 : Fin 5) = 0) :
    Row.mk (7*a) (2+7*b) (2+7*c) (2+7*d) (2+7*e) ∈ options := by
  have test : ∀ a b c d e : Fin 5,
      a.val+b.val+c.val+d.val+e.val = 4 →
      (7*a.val) • (0 : Fin 5) + (2+7*b.val) • (1 : Fin 5) + (2+7*c.val) • (2 : Fin 5) +
        (2+7*d.val) • (3 : Fin 5) + (2+7*e.val) • (4 : Fin 5) = 0 →
      Row.listed (Row.mk (7*a.val) (2+7*b.val) (2+7*c.val) (2+7*d.val)
        (2+7*e.val)) options = true := by
    decide +kernel
  exact Row.mem (test ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ ⟨e,by omega⟩ h z)

theorem Rule.word (rule : Rule A B) (n : Fintype.card G = 18) {t : G} (ht : t ≠ 1) :
    columnRow A B t ∈ options := by
  let f := columnRow A B t
  have s : (∑ i, f.get i) = 36 := by
    simp only [f,get_columnRow,sum_add_distrib,column_sum,n]
  have m : (∑ i, f.get i • i) = (0 : Fin 5) := by
    simp only [f,get_columnRow,add_smul,sum_add_distrib,column_moment,zero_add]
  have bounds (i : Fin 5) : f.get i = (if i = 0 then 0 else 2) + 7*(f.get i/7) :=
    (Nat.mod_add_div (f.get i) 7).symm.trans (by
      rw [show f.get i % 7 = _ from rule t ht i])
  have a : f.a = 7*(f.a/7) := by
    have q := bounds 0
    rw [ite_eq_left rfl,zero_add] at q
    exact q
  have b : f.b = 2+7*(f.b/7) := bounds 1
  have c : f.c = 2+7*(f.c/7) := bounds 2
  have d : f.d = 2+7*(f.d/7) := bounds 3
  have e : f.e = 2+7*(f.e/7) := bounds 4
  rw [Row.sum_get] at s
  simp only [Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton,← add_assoc] at m
  change f.a • (0 : Fin 5) + f.b • (1 : Fin 5) + f.c • (2 : Fin 5) +
    f.d • (3 : Fin 5) + f.e • (4 : Fin 5) = 0 at m
  change Row.mk f.a f.b f.c f.d f.e ∈ options
  rw [a,b,c,d,e] at m ⊢
  exact enumerate _ _ _ _ _ (by omega) m

end ConductorDescent.Interval.Pentad
