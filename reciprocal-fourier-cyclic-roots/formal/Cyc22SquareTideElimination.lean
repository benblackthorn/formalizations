module

public import Cyc22SquareTideSingletonCost

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

namespace Recovery
open Cyc22.Eleven
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Division-free elimination test. At each pivot all remaining rows
are rescaled by that same nonzero pivot. -/
@[expose] def hunt {K : Type} [Zero K] [DecidableEq K] : (n : ℕ) → (Fin n → K) → Option (Fin n)
  | 0,_ => none
  | n+1,u =>
    if u 0=0 then (hunt n fun i => u i.succ).map Fin.succ else some 0

/-- Interchange index zero and j while fixing all other indices. -/
@[expose] def flipIndex {n : ℕ} (j i : Fin (n+1)) : Fin (n+1) :=
  if i=0 then j else if i=j then 0 else i

/-- Interchange row zero and row j of A. -/
@[expose] def rotate {K : Type} {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (j : Fin (n+1)) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  Matrix.of fun i t => A (flipIndex j i) t

/-- The matrix of two by two minors that use the first row and first column. -/
@[expose] def shrink {K : Type} [CommRing K] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ

/-- Detect a missing pivot by successive row interchanges and division-free elimination. -/
@[expose] def blank {K : Type} [CommRing K] [DecidableEq K] :
    (n : ℕ) → Matrix (Fin n) (Fin n) K → Bool
  | 0,_ => false
  | n+1,A => match hunt (n+1) (fun i => A i 0) with
    | none => true
    | some j => blank n (shrink (rotate A j))

theorem hunt_spec {K : Type} [Zero K] [DecidableEq K] (n : ℕ) (u : Fin n → K) :
    match hunt n u with
    | none => ∀ i,u i=0
    | some j => u j≠0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    by_cases z : u 0=0
    · have t := ih (fun i => u i.succ)
      rw [hunt,ite_eq_left z]
      cases h : hunt n (fun i => u i.succ) with
      | none =>
        rw [h] at t
        change ∀ i,u i=0
        intro i
        exact Fin.cases z (fun j => t j) i
      | some j =>
        rw [h] at t
        exact t
    · rw [hunt,ite_eq_right z]
      exact z

theorem flip_twice {n : ℕ} (j i : Fin (n+1)) :
    flipIndex j (flipIndex j i)=i := by
  by_cases u : i=0
  · subst i
    by_cases p : j=0 <;> simp [flipIndex,p]
  by_cases v : i=j
  · subst i
    simp [flipIndex,u]
  · simp [flipIndex,u,v]

end Recovery
end Tide
end Regular
end Grading
end Cyc22.Rect
