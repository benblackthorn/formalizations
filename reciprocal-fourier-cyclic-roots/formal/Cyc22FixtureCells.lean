module

public section

/- Solution fixture. The cover checks concern only the finite index types. No single decide is
used on an entire rank test. -/
namespace Cyc22.Eleven.Fixture

/-- Ordered vector built from 8 supplied entries for the evaluation tables. -/
@[expose]
def vec8 {A : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : A) (i : Fin 8) : A :=
  match i.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | 5 => a5
  | 6 => a6
  | _ => a7

theorem cover8 (P : Fin 8 → Prop)
    (h0 : P 0)
    (h1 : P 1)
    (h2 : P 2)
    (h3 : P 3)
    (h4 : P 4)
    (h5 : P 5)
    (h6 : P 6)
    (h7 : P 7) : ∀ i, P i := by
  intro i
  have hlist : ∀ t : Fin 8,
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by decide
  rcases hlist i with e0|e1|e2|e3|e4|e5|e6|e7 <;> subst i <;> assumption

/-- Ordered vector built from 9 supplied entries for the evaluation tables. -/
@[expose]
def vec9 {A : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : A) (i : Fin 9) : A :=
  match i.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | 5 => a5
  | 6 => a6
  | 7 => a7
  | _ => a8

theorem cover9 (P : Fin 9 → Prop)
    (h0 : P 0)
    (h1 : P 1)
    (h2 : P 2)
    (h3 : P 3)
    (h4 : P 4)
    (h5 : P 5)
    (h6 : P 6)
    (h7 : P 7)
    (h8 : P 8) : ∀ i, P i := by
  intro i
  have hlist : ∀ t : Fin 9,
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by decide
  rcases hlist i with e0|e1|e2|e3|e4|e5|e6|e7|e8 <;> subst i <;> assumption

/-- Ordered vector built from 10 supplied entries for the evaluation tables. -/
@[expose]
def vec10 {A : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : A) (i : Fin 10) : A :=
  match i.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | 5 => a5
  | 6 => a6
  | 7 => a7
  | 8 => a8
  | _ => a9

theorem cover10 (P : Fin 10 → Prop)
    (h0 : P 0)
    (h1 : P 1)
    (h2 : P 2)
    (h3 : P 3)
    (h4 : P 4)
    (h5 : P 5)
    (h6 : P 6)
    (h7 : P 7)
    (h8 : P 8)
    (h9 : P 9) : ∀ i, P i := by
  intro i
  have hlist : ∀ t : Fin 10,
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 := by decide
  rcases hlist i with e0|e1|e2|e3|e4|e5|e6|e7|e8|e9 <;> subst i <;> assumption

end Cyc22.Eleven.Fixture
