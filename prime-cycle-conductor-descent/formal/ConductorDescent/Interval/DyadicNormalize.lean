module

public import ConductorDescent.Interval.DyadicSplit
public import ConductorDescent.Interval.DigitsColumns

/-!
# Choosing the unit on the seventh axis

A common change of generator and independent reorderings of the
three blocks reduce the first row to one of sixteen inventories.
-/

public section

namespace ConductorDescent.Interval.Dyadic

open Digits

universe u

variable {G : Type u} [Fintype G] {A B : G → Fin 7}

/-- A singleton at zero and three blocks of five, with repetitions allowed. -/
@[expose]
def Inventory (A : G → Fin 7) (a b c : Fin 7) : Prop :=
  ∀ i, (sites A i).card = (if i = 0 then 1 else 0) + (if i = a then 5 else 0) +
    (if i = b then 5 else 0) + (if i = c then 5 else 0)

/-- Put the labels of three blocks into nondecreasing order. -/
@[expose]
def ordered (a b c : Fin 7) : Fin 7 × Fin 7 × Fin 7 :=
  let x := min a b
  let y := max a b
  (min x c,max x (min y c),max y c)

/-- Read the three labels as natural numbers. -/
@[expose]
def index (p : Fin 7 × Fin 7 × Fin 7) : ℕ × ℕ × ℕ :=
  (p.1.val,p.2.1.val,p.2.2.val)

theorem sorted (a b c : Fin 7) :
    let p := ordered a b c
    p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 := by
  exact (by decide +kernel : ∀ a b c : Fin 7,
    let p := ordered a b c
    p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2) a b c

theorem Inventory.sorted {a b c : Fin 7} (h : Inventory A a b c) :
    let p := ordered a b c
    Inventory A p.1 p.2.1 p.2.2 := by
  have add : ∀ a b c i : Fin 7,
      let f (j : Fin 7) := if i = j then 5 else 0
      let p := ordered a b c
      f a + (f b + f c) = f p.1 + (f p.2.1 + f p.2.2) := by decide +kernel
  intro p i
  rw [h,add_assoc,add_assoc,add_assoc,add_assoc]
  exact congrArg ((if i = 0 then 1 else 0) + ·) (add a b c i)

theorem representative (a b c : Fin 7) :
    ∃ t : Fin 7, t ≠ 0 ∧ index (ordered (t*a) (t*b) (t*c)) ∈ firsts := by
  exact (by decide +kernel : ∀ a b c : Fin 7, ∃ t : Fin 7,
    t ≠ 0 ∧ index (ordered (t*a) (t*b) (t*c)) ∈ firsts) a b c

private theorem bijective {t : Fin 7} (ne : t ≠ 0) :
    Function.Bijective (t * ·) := by
  have h : ∀ t a b : Fin 7, t ≠ 0 → t*a = t*b → a = b := by decide +kernel
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun x y => h t x y ne,rfl⟩

theorem Inventory.scale {a b c t : Fin 7} (h : Inventory A a b c) (ne : t ≠ 0) :
    Inventory (fun x => t * A x) (t*a) (t*b) (t*c) := by
  intro i
  obtain ⟨j,rfl⟩ := (bijective ne).surjective i
  have z : t * j = 0 ↔ j = 0 := by
    simpa using (bijective ne).injective.eq_iff (a := j) (b := 0)
  have e : sites (fun x => t * A x) (t*j) = sites A j := by
    simp only [sites,(bijective ne).injective.eq_iff]
  rw [e,h]
  simp only [(bijective ne).injective.eq_iff,z]

variable [Group G]

/-- At every nonidentity lag each nonzero seventh difference occurs
twice modulo five in the two rows together. -/
@[expose]
def Rule (A B : G → Fin 7) : Prop :=
  ∀ t : G, t ≠ 1 → ∀ d : Fin 7, d ≠ 0 → (column A t d + column B t d) % 5 = 2

theorem Rule.scale {u : Fin 7} (h : Rule A B) (ne : u ≠ 0) :
    Rule (fun x => u*A x) (fun x => u*B x) := by
  intro t ht d hd
  obtain ⟨j,rfl⟩ := (bijective ne).surjective d
  have c (F : G → Fin 7) : column (fun x => u * F x) t (u*j) = column F t j := by
    simp only [column,← mul_sub,(bijective ne).injective.eq_iff]
  rw [c,c]
  exact h t ht j fun e => hd (by simp [e])

end ConductorDescent.Interval.Dyadic
