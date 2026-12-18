module

public import ConductorDescent.SmallNorm.TernaryAvailable

/-!
# Traversing the nine unanchored positions

Each continuation consumes one index. Keeping the arguments separate
avoids decoding the same sequence of eleven indices at every lag.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

/-- Test the continuation on every allowed sequence of one unused index. -/
@[expose]
def visit1 (m r : ℕ) (f : ℕ → Bool) :=
  (choices m r).all fun j => f j

/-- Test the continuation on every allowed sequence of two unused indices. -/
@[expose]
def visit2 (m r : ℕ) (f : ℕ → ℕ → Bool) :=
  (choices m r).all fun j => visit1 m (advance r j) (f j)

/-- Test the continuation on every allowed sequence of three unused indices. -/
@[expose]
def visit3 (m r : ℕ) (f : ℕ → ℕ → ℕ → Bool) :=
  (choices m r).all fun j => visit2 m (advance r j) (f j)

/-- Test the continuation on every allowed sequence of four unused indices. -/
@[expose]
def visit4 (m r : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) :=
  (choices m r).all fun j => visit3 m (advance r j) (f j)

/-- Test the continuation on every allowed sequence of five unused indices. -/
@[expose]
def visit5 (m r : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :=
  (choices m r).all fun j => visit4 m (advance r j) (f j)

variable {n r : ℕ} {p : Equiv.Perm (Fin 11)}

theorem visit1_applies (hn : n < 60) (h : First n p)
    (a : p 0 = 0) (b : p 1 = 1) (s : Remaining p 10 r)
    {f : ℕ → Bool} (ok : visit1 (limits n) r f = true) :
    f (p 10).val = true := by
  rw [visit1, List.all_eq_true] at ok
  have t := ok _ (s.mem hn h a b 10 rfl (by decide))
  exact t

theorem visit2_applies (hn : n < 60) (h : First n p)
    (a : p 0 = 0) (b : p 1 = 1) (s : Remaining p 9 r)
    {f : ℕ → ℕ → Bool} (ok : visit2 (limits n) r f = true) :
    f (p 9).val (p 10).val = true := by
  rw [visit2, List.all_eq_true] at ok
  have t := ok _ (s.mem hn h a b 9 rfl (by decide))
  exact visit1_applies hn h a b (s.step 9 rfl) t

theorem visit3_applies (hn : n < 60) (h : First n p)
    (a : p 0 = 0) (b : p 1 = 1) (s : Remaining p 8 r)
    {f : ℕ → ℕ → ℕ → Bool} (ok : visit3 (limits n) r f = true) :
    f (p 8).val (p 9).val (p 10).val = true := by
  rw [visit3, List.all_eq_true] at ok
  have t := ok _ (s.mem hn h a b 8 rfl (by decide))
  exact visit2_applies hn h a b (s.step 8 rfl) t

theorem visit4_applies (hn : n < 60) (h : First n p)
    (a : p 0 = 0) (b : p 1 = 1) (s : Remaining p 7 r)
    {f : ℕ → ℕ → ℕ → ℕ → Bool} (ok : visit4 (limits n) r f = true) :
    f (p 7).val (p 8).val (p 9).val (p 10).val = true := by
  rw [visit4, List.all_eq_true] at ok
  have t := ok _ (s.mem hn h a b 7 rfl (by decide))
  exact visit3_applies hn h a b (s.step 7 rfl) t

theorem visit5_applies (hn : n < 60) (h : First n p)
    (a : p 0 = 0) (b : p 1 = 1) (s : Remaining p 6 r)
    {f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (ok : visit5 (limits n) r f = true) :
    f (p 6).val (p 7).val (p 8).val (p 9).val (p 10).val = true := by
  rw [visit5, List.all_eq_true] at ok
  have t := ok _ (s.mem hn h a b 6 rfl (by decide))
  exact visit4_applies hn h a b (s.step 6 rfl) t

/-- A test of nine indices with anchors zero and one understood. -/
abbrev Check := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
