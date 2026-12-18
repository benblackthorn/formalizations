module

public import ConductorDescent.Interval.DigitsEnergy

/-!
# Four columns of three populations

Use the marked grade and three distinct nonzero indices.
For a shape with fewer grades the extra columns are zero.
The fourth column is forced by the fibre size.
-/

public section

namespace ConductorDescent.Interval.Third

universe u v

open Boundary Finset Digits
open scoped Classical

/-- The four displayed columns of a row profile. -/
abbrev Row := Nine.Triple × Nine.Triple × Nine.Triple × Nine.Triple

/-- Place nonzero grades in three columns, filling unused indices in repeated shapes. -/
@[expose]
def layout (p : Digits.Triple) : Digits.Triple :=
  (if p.1 = 0 ∨ p.1 = p.2.1 then 2 else p.1,
   if p.2.1 = p.2.2 then 3 else p.2.1, p.2.2)

/-- A valid set of indices and the required choice of a second grade. -/
@[expose]
def Valid (p : Digits.Triple) : Prop :=
  let q := layout p
  q.1 ≠ 0 ∧ q.2.1 ≠ 0 ∧ q.2.2 ≠ 0 ∧
  q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2 ∧
  (p.2.1 = q.2.1 ∨ (p.2.1 = q.2.2 ∧ q.2.1 = 3)) ∧
  ∀ i, i ≠ 0 → i ≠ q.1 → i ≠ q.2.1 → i ≠ q.2.2 → counts p 1 i = 0

instance (p : Digits.Triple) : Decidable (Valid p) := by unfold Valid; infer_instance

theorem valid {p : Shape} (hp : p ∈ shapes) (nz : p ≠ ((0,0,0), (0,0,0))) :
    Valid p.1 ∧ Valid p.2 := by
  have all : (shapes.all fun s =>
      decide (s = ((0,0,0), (0,0,0)) ∨ Valid s.1 ∧ Valid s.2)) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp all _ hp)).resolve_left nz

/-- Read all four columns in the same cyclic order. -/
@[expose]
def read (D : Strip) (p : Digits.Triple) : Row :=
  let q := layout p
  (triple D 0 1, triple D q.1 1, triple D q.2.1 1, triple D q.2.2 1)

/-- Return a displayed column or zero at an absent index. -/
@[expose]
def select (p : Digits.Triple) (r : Row) (j : Fin 7) : Nine.Triple :=
  let q := layout p
  if j = 0 then r.1 else if j = q.1 then r.2.1 else
  if j = q.2.1 then r.2.2.1 else if j = q.2.2 then r.2.2.2 else (0,0,0)

variable {p : Digits.Triple} {A : Grid} {D : Strip}

theorem missing (a : Frame 9 (counts p 1) A D) (v : Valid p) {i : Fin 7}
    (pos : i ≠ 0) (b : i ≠ (layout p).1) (c : i ≠ (layout p).2.1)
    (d : i ≠ (layout p).2.2) (y : Nine.Three) : D y i = 0 := by
  have eq := a.totals i
  rw [v.2.2.2.2.2.2.2 i pos b c d, zero_mul] at eq
  have := single_le_sum (s := univ) (f := fun z => D z i)
    (fun _ _ => Nat.zero_le _) (mem_univ y)
  omega

theorem select_read (a : Frame 9 (counts p 1) A D) (v : Valid p) (i : Fin 7) :
    select p (read D p) i = triple D i 1 := by
  simp only [select, read]
  split_ifs <;> try subst i; rfl
  rename_i z b c d
  simp only [triple, missing a v z b c d]

theorem terms (a : Frame 9 (counts p 1) A D) (v : Valid p)
    (f : Fin 7 → ℕ) (z : ∀ i, (∀ y, D y i = 0) → f i = 0) :
    f 0 + f (layout p).1 + f (layout p).2.1 + f (layout p).2.2 = ∑ i, f i := by
  let q := layout p
  have eq : ∑ i ∈ ({0, q.1, q.2.1, q.2.2} : Finset (Fin 7)), f i = ∑ i, f i := by
    refine sum_subset (subset_univ _) fun i _ h => ?_
    simp only [mem_insert, mem_singleton, not_or] at h
    exact z i (missing a v h.1 h.2.1 h.2.2.1 h.2.2.2)
  obtain ⟨b,c,d,u,w,t,_⟩ := v
  simp only [q, sum_insert, mem_insert, mem_singleton, b.symm, c.symm, d.symm,
    u, w, t, not_false_eq_true, or_self, sum_singleton] at eq
  simpa only [add_assoc] using eq

theorem four (a : Frame 9 (counts p 1) A D) (v : Valid p) (y : Nine.Three) :
    D y 0 + D y (layout p).1 + D y (layout p).2.1 + D y (layout p).2.2 = 9 := by
  exact (terms a v (D y) (fun _ zero => zero y)).trans (a.size y)

end ConductorDescent.Interval.Third
