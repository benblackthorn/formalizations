module

public import ConductorDescent.Interval.PrismMixed
public import ConductorDescent.Interval.PrismNorm

/-!
# Reading a word from either binary row

Prescribed numbers of sites determine the possibilities
at a single colour. Subtract the leading population from
the total before processing the tail.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

private theorem single (x : Nine.Triple) (hi : number x ≤ 2) :
    x ∈ choices (number x) := by
  have h : ∀ a b c : Fin 3, let t := (a.val,b.val,c.val)
      number t ≤ 2 → t ∈ choices (number t) := by decide
  rcases x with ⟨a,b,c⟩
  simp only [number] at hi
  exact h ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ hi

theorem words_mem (l : List Nine.Triple) (hi : ∀ x ∈ l, number x ≤ 2) :
    l ∈ words (total l) (l.map number) := by
  induction l with
  | nil => simp [words]
  | cons x l ih =>
    rw [List.map_cons, words]
    refine List.mem_flatMap.mpr ⟨_,single x (hi _ (List.mem_cons_self ..)),?_⟩
    have h : x.1 ≤ (total (x::l)).1 ∧ x.2.1 ≤ (total (x::l)).2.1 ∧
        x.2.2 ≤ (total (x::l)).2.2 := by simp [total]
    rw [ite_eq_left h]
    refine List.mem_map.mpr ⟨l,?_,rfl⟩
    simp only [total, Nat.add_sub_cancel_left, Prod.mk.eta]
    exact ih (fun y m => hi _ (List.mem_cons_of_mem _ m))

variable {A : Grid} {D : Strip} {m : Fin 7 → ℕ}

theorem total_line (a : Frame 9 m A D) (i : Fin 7) :
    total (line A i) = triple D i 1 := by
  simp only [line, colours, List.map_cons, List.map_nil, total, profile,
    triple, mul_one, a.fold, Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  rfl

theorem marked_mem (a : Frame 9 m A D) {n : ℕ} (h : m 0 = n) (hi : n ≤ 2) :
    line A 0 ∈ words (triple D 0 1) (marks n) := by
  have eq (c : Fin 7) : number (profile A 0 c) = if c = 0 then n-1 else n := by
    have s := number_eq a 0 c
    simp only [true_and] at s
    split at s <;> split <;> omega
  have l : (line A 0).map number = marks n := by
    simp only [line, colours, List.map_cons, List.map_nil, eq]
    rfl
  rw [← total_line a, ← l]
  apply words_mem
  intro x mem
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
  rw [eq]
  split <;> omega

theorem even_mem (a : Frame 9 m A D) {n : ℕ} (h : m 0 = n) (hi : n ≤ 2) :
    spectrum (entry A 0) ∈ candidates n (triple D 0 1) := by
  exact List.mem_map.mpr ⟨line A 0,marked_mem a h hi,transform_eq A 0⟩

end ConductorDescent.Interval.Prism
