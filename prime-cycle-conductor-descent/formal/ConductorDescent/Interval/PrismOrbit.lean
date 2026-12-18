module

public import ConductorDescent.Basic.LabelSets
public import ConductorDescent.Interval.PrismCodes

/-!
# Covering the seven centres by affine changes of coordinates

Translate the value at colour zero to zero. The remaining
six ternary digits give an index from zero through 728.
A bit for each index records an actual image of a representative.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- The six noninitial digits in base three. -/
def key (r : Code) : ℕ :=
  (r 1).val + 3*(r 2).val + 9*(r 3).val + 27*(r 4).val +
    81*(r 5).val + 243*(r 6).val

/-- An affine indexing of colours, with time beginning at colour zero. -/
def orbit (r : Code) (a b : Fin 7) (e : Bool) : Code :=
  fun i => signedIndex e (r (a*i+b) - r b)

/-- All normalized images. -/
def images : List Code :=
  (List.finRange 16).flatMap fun j =>
  indices.flatMap fun a => colours.flatMap fun b =>
    [orbit (canonical j) a b false,orbit (canonical j) a b true]

/-- Indices present in the list, added to the initial set. -/
def markAll (l : List Code) (start : ℕ) : ℕ :=
  l.foldl (fun v r => v ||| (1 <<< key r)) start

private theorem present (l : List Code) (s n : ℕ)
    (h : (markAll l s).testBit n = true) :
    s.testBit n = true ∨ ∃ r ∈ l, key r = n := by
  induction l generalizing s with
  | nil => exact .inl h
  | cons r l ih =>
    rcases ih (s ||| (1 <<< key r)) h with seen | ⟨q,hq,eq⟩
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft] at seen
      rcases seen with t | t
      · exact .inl t
      right
      refine ⟨r,List.mem_cons_self ..,?_⟩
      simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero] at t
      omega
    exact .inr ⟨_,List.mem_cons_of_mem _ hq,eq⟩

private theorem complete : markAll images 0 = 2^729-1 := by decide +kernel

private theorem recover {r s : Code} (same : key r = key s) (start : r 0 = s 0) :
    r = s := by
  unfold key at same
  funext i
  fin_cases i
  · exact start
  · change r 1 = s 1
    omega
  · change r 2 = s 2
    omega
  · change r 3 = s 3
    omega
  · change r 4 = s 4
    omega
  · change r 5 = s 5
    omega
  · change r 6 = s 6
    omega

theorem covered (r : Code) :
    ∃ (j : Fin 16) (a b : Fin 7) (e : Bool), a ≠ 0 ∧
      ∀ i, signedIndex e (r i) - signedIndex e (r 0) = canonical j (a*i+b) - canonical j b := by
  let q : Code := fun i => r i - r 0
  have small : key q < 729 := by unfold key; omega
  have hit : (markAll images 0).testBit (key q) = true := by
    rw [complete, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true small
  obtain z | ⟨s,mem,eq⟩ := present images 0 (key q) hit
  · simp at z
  obtain ⟨j,_,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨a,ha,m⟩ := List.mem_flatMap.mp m
  obtain ⟨b,_,m⟩ := List.mem_flatMap.mp m
  have nz : a ≠ 0 := fun e => by subst a; exact (by decide : 0 ∉ indices) ha
  obtain ⟨e,rfl⟩ : ∃ e, s = orbit (canonical j) a b e := by
    rcases List.mem_cons.mp m with l | r
    · exact ⟨false,l⟩
    exact ⟨true,List.mem_singleton.mp r⟩
  have v := recover eq (by simp [orbit,q,signedIndex])
  refine ⟨j,a,b,e,nz,fun i => ?_⟩
  have t := congrFun v i
  cases e
  · exact t.symm
  simp only [orbit,signedIndex,q,ite_true] at t ⊢
  rw [neg_sub_neg, ← neg_sub (r i), ← t, neg_neg]

end ConductorDescent.Interval.Prism
