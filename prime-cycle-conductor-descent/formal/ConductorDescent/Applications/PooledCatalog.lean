module

public import Mathlib.Data.Nat.Basic

/-!
# Representatives for the supports up to multiplication by a unit
-/

public section

namespace ConductorDescent.Pooled

/-- Family 1 of positive representatives. -/
@[expose]
def group1 : List (List ℕ) :=
  [[1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 7], [1, 9], [1, 10]]

/-- Family 2 of positive representatives. -/
@[expose]
def group2 : List (List ℕ) :=
  [[1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 2, 8], [1, 2, 9], [1, 2, 10],
   [1, 2, 11], [1, 3, 4], [1, 3, 5]]

/-- Family 3 of positive representatives. -/
@[expose]
def group3 : List (List ℕ) :=
  [[1, 3, 7], [1, 3, 8], [1, 3, 10], [1, 4, 5], [1, 4, 6], [1, 4, 10], [1, 4, 11],
   [1, 5, 7], [1, 5, 9], [1, 5, 10], [1, 9, 10]]

/-- Family 4 of positive representatives. -/
@[expose]
def group4 : List (List ℕ) :=
  [[1, 2, 3, 4], [1, 2, 3, 5], [1, 2, 3, 6], [1, 2, 3, 7], [1, 2, 3, 8], [1, 2, 3, 9],
   [1, 2, 3, 10], [1, 2, 3, 11], [1, 2, 3, 12], [1, 2, 4, 5], [1, 2, 4, 7], [1, 2, 4, 8],
   [1, 2, 4, 9]]

/-- Family 5 of positive representatives. -/
@[expose]
def group5 : List (List ℕ) :=
  [[1, 2, 4, 10], [1, 2, 4, 11], [1, 2, 5, 6], [1, 2, 5, 7], [1, 2, 5, 8], [1, 2, 5, 9],
   [1, 2, 5, 10], [1, 2, 5, 11], [1, 2, 6, 7], [1, 2, 6, 8], [1, 2, 6, 9], [1, 2, 6, 10],
   [1, 2, 6, 11]]

/-- Family 6 of positive representatives. -/
@[expose]
def group6 : List (List ℕ) :=
  [[1, 2, 7, 8], [1, 2, 7, 10], [1, 2, 7, 11], [1, 2, 8, 10], [1, 2, 9, 10], [1, 2, 9, 11],
   [1, 2, 10, 11], [1, 3, 4, 5], [1, 3, 4, 7], [1, 3, 4, 9], [1, 3, 4, 10], [1, 3, 5, 7],
   [1, 3, 5, 8]]

/-- Family 7 of positive representatives. -/
@[expose]
def group7 : List (List ℕ) :=
  [[1, 3, 5, 9], [1, 3, 5, 10], [1, 3, 6, 8], [1, 3, 7, 10], [1, 4, 5, 6], [1, 4, 5, 10],
   [1, 4, 5, 11], [1, 4, 6, 9], [1, 4, 6, 10], [1, 4, 10, 11], [1, 5, 7, 10], [1, 5, 9, 10]]

/-- Family 8 of positive representatives. -/
@[expose]
def group8 : List (List ℕ) :=
  [[1, 2, 3, 4, 5], [1, 2, 3, 4, 6], [1, 2, 3, 4, 7], [1, 2, 3, 4, 8], [1, 2, 3, 4, 9],
   [1, 2, 3, 4, 10], [1, 2, 3, 4, 11], [1, 2, 3, 4, 12], [1, 2, 3, 5, 6], [1, 2, 3, 5, 7],
   [1, 2, 3, 5, 8], [1, 2, 3, 5, 9], [1, 2, 3, 5, 10], [1, 2, 3, 5, 11], [1, 2, 3, 5, 12],
   [1, 2, 3, 6, 7]]

/-- Family 9 of positive representatives. -/
@[expose]
def group9 : List (List ℕ) :=
  [[1, 2, 3, 6, 8], [1, 2, 3, 6, 9], [1, 2, 3, 6, 10], [1, 2, 3, 6, 11], [1, 2, 3, 6, 12],
   [1, 2, 3, 7, 8], [1, 2, 3, 7, 9], [1, 2, 3, 7, 10], [1, 2, 3, 7, 11], [1, 2, 3, 7, 12],
   [1, 2, 3, 8, 10], [1, 2, 3, 8, 12], [1, 2, 3, 9, 10], [1, 2, 3, 9, 11], [1, 2, 3, 9, 12],
   [1, 2, 3, 10, 11]]

/-- Family 10 of positive representatives. -/
@[expose]
def group10 : List (List ℕ) :=
  [[1, 2, 3, 10, 12], [1, 2, 4, 5, 7], [1, 2, 4, 5, 8], [1, 2, 4, 5, 10], [1, 2, 4, 5, 11],
   [1, 2, 4, 5, 12], [1, 2, 4, 7, 8], [1, 2, 4, 7, 10], [1, 2, 4, 7, 12], [1, 2, 4, 9, 10],
   [1, 2, 4, 9, 11], [1, 2, 4, 10, 11], [1, 2, 5, 6, 7], [1, 2, 5, 6, 8], [1, 2, 5, 6, 9],
   [1, 2, 5, 6, 10]]

/-- Family 11 of positive representatives. -/
@[expose]
def group11 : List (List ℕ) :=
  [[1, 2, 5, 6, 11], [1, 2, 5, 7, 8], [1, 2, 5, 7, 10], [1, 2, 5, 7, 11], [1, 2, 5, 8, 10],
   [1, 2, 5, 8, 11], [1, 2, 5, 9, 10], [1, 2, 5, 9, 11], [1, 2, 5, 10, 11], [1, 2, 6, 7, 8],
   [1, 2, 6, 7, 10], [1, 2, 6, 7, 11], [1, 2, 6, 8, 10], [1, 2, 6, 8, 11], [1, 2, 6, 9, 10],
   [1, 2, 6, 9, 11]]

/-- Family 12 of positive representatives. -/
@[expose]
def group12 : List (List ℕ) :=
  [[1, 2, 6, 10, 11], [1, 2, 7, 8, 10], [1, 2, 8, 10, 11], [1, 2, 9, 10, 11],
   [1, 3, 4, 5, 7], [1, 3, 4, 5, 9], [1, 3, 4, 5, 10], [1, 3, 4, 9, 10], [1, 3, 5, 6, 11],
   [1, 3, 5, 7, 10], [1, 3, 5, 8, 10], [1, 4, 5, 6, 9], [1, 4, 5, 6, 10], [1, 4, 5, 10, 11],
   [1, 4, 6, 9, 10], [1, 4, 6, 9, 11]]

/-- A list of signed supports, given by their positive halves. -/
@[expose]
def catalog : List (List ℕ) :=
  group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++
    group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12

end ConductorDescent.Pooled
