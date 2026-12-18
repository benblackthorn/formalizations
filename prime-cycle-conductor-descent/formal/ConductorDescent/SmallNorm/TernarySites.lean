module

public import ConductorDescent.SmallNorm.TernaryClasses
public import ConductorDescent.SmallNorm.TernaryCatalogue

/-!
# Directed pairs in the dense readings

A useful lag in the two-class case has one or three products in
each direction. In the three-class case there is an orientation
of the two larger classes so that the two short directions have
one occurrence each, while the long directions have three and
two occurrences. More than half the lags are useful
in each retained dense reading.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Finset Fin.CommRing

/-- Index of the coset at an ordinary time position. -/
@[expose]
def Item.classAt (x : Item) (i : Fin 11) := x.atSite i / 15

/-- Number of directed pairs between two classes at the specified lag. -/
@[expose]
def Item.arrows (x : Item) (s : Fin 10) (a b : ℕ) :=
  ∑ i : Fin 11, if x.classAt i = a ∧ x.classAt (i + lag s) = b then 1 else 0

/-- Directed pair counts of the three-class pattern in the indicated orientation. -/
@[expose]
def Item.threeClasses (x : Item) (s : Fin 10) (a b : ℕ) :=
  x.arrows s 0 a = 1 ∧ x.arrows s b 0 = 1 ∧ x.arrows s a b = 3 ∧
    x.arrows s a 0 = 0 ∧ x.arrows s 0 b = 0 ∧ x.arrows s b a = 2

/-- The lag gives a permitted two-class or three-class pattern of directed pairs. -/
@[expose]
def Item.useful (x : Item) (s : Fin 10) :=
  if x.n = 25 then x.threeClasses s 1 2 ∨ x.threeClasses s 2 1
  else x.arrows s 0 1 = (if x.n = 39 then 3 else 1) ∧
       x.arrows s 1 0 = (if x.n = 39 then 3 else 1)

instance threeDec (x : Item) (s : Fin 10) (a b : ℕ) : Decidable (x.threeClasses s a b) := by
  unfold Item.threeClasses
  infer_instance

instance usefulDec (x : Item) (s : Fin 10) : Decidable (x.useful s) := by
  unfold Item.useful
  infer_instance

/-- At least six of the ten nonidentity lags are useful. -/
@[expose]
def Item.many (x : Item) := 6 ≤ (univ.filter x.useful).card

instance manyDec (x : Item) : Decidable x.many := by
  unfold Item.many
  infer_instance

/-- Check the useful lag bound for all dense readings in a catalogue interval. -/
@[expose]
def denseRange (a n : ℕ) :=
  (List.range n).all fun i =>
    let x := catalogue (a + i)
    decide (dense x.n → x.many)

variable {a n m i : ℕ}

theorem dense_mem (ok : denseRange a n = true) (lo : a ≤ i) (hi : i < a + n) :
    dense (catalogue i).n → (catalogue i).many := by
  have h := of_decide_eq_true
    (List.all_eq_true.mp ok (i - a) (List.mem_range.mpr (by omega)))
  rw [Nat.add_sub_of_le lo] at h
  exact h

theorem dense_join (left : denseRange a n = true) (right : denseRange (a + n) m = true) :
    denseRange a (n + m) = true := by
  apply List.all_eq_true.mpr
  intro j mem
  apply decide_eq_true
  have lt := List.mem_range.mp mem
  by_cases test : j < n
  · exact dense_mem left (by omega) (by omega)
  exact dense_mem right (by omega) (by omega)

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
