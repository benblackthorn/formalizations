module

public import RFT31ThreeCountsStatement
import Mathlib.Data.ZMod.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.ThreeCounts

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

open Mod60 Mod60.LagKey

/-- Enumerated unit of the time group with its inverse. -/
abbrev unitAt (k : Fin 12) : Timeˣ :=
  match k.val with
  | 0 => ⟨1,1,by decide,by decide⟩
  | 1 => ⟨3,9,by decide,by decide⟩
  | 2 => ⟨5,21,by decide,by decide⟩
  | 3 => ⟨7,15,by decide,by decide⟩
  | 4 => ⟨9,3,by decide,by decide⟩
  | 5 => ⟨11,19,by decide,by decide⟩
  | 6 => ⟨15,7,by decide,by decide⟩
  | 7 => ⟨17,23,by decide,by decide⟩
  | 8 => ⟨19,11,by decide,by decide⟩
  | 9 => ⟨21,5,by decide,by decide⟩
  | 10 => ⟨23,17,by decide,by decide⟩
  | 11 => ⟨25,25,by decide,by decide⟩
  | _ => 1

/-- Index of a time unit in the explicit enumeration. -/
abbrev indexOf (j : Time) : Fin 12 :=
  match j.val with
  | 1 => 0
  | 3 => 1
  | 5 => 2
  | 7 => 3
  | 9 => 4
  | 11 => 5
  | 15 => 6
  | 17 => 7
  | 19 => 8
  | 21 => 9
  | 23 => 10
  | 25 => 11
  | _ => 0

theorem readBack : ∀ i, indexOf (unitAt i) = i := by decide

theorem recoverUnit : ∀ x y : Time, x*y = 1 → (unitAt (indexOf x) : Time) = x :=
  by decide

/-- Bijection from the enumerating indices to time units. -/
def unitEquiv : Fin 12 ≃ Timeˣ where
  toFun := unitAt
  invFun u := indexOf u
  left_inv := readBack
  right_inv u := Units.ext (recoverUnit u u.inv u.val_inv)

/-- Identification of the original time labels with residues modulo 26. -/
def originalTimes : Fin 26 ≃ Time where
  toFun i := i.val
  invFun j := ⟨j.val,ZMod.val_lt j⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv j := ZMod.natCast_zmod_val j

theorem walkCount (X : Digits) (b : Bool) (d : Time) (n : ℕ) :
    walk X b d n = ∑ j ∈ Finset.range n, tick (symbol X b d j) := by
  induction n with
  | zero => simp [walk]
  | succ n ih => rw [walk,ih,Finset.sum_range_succ]

theorem readRow (X : Digits) (b : Bool) (d : Time) :
    walk X b d 26 = perRow X b d := by
  rw [walkCount, ← Fin.sum_univ_eq_sum_range (fun i : ℕ => tick (symbol X b d i)) 26]
  exact Fintype.sum_equiv originalTimes _ _ (fun _ => rfl)

theorem readAll (X : Digits) :
    score X = ∑ i : Fin 12, probe X (unitAt i) := by
  symm
  refine Fintype.sum_equiv unitEquiv _ _ ?_
  intro i
  rw [probe,readRow,readRow]; rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.ThreeCounts
