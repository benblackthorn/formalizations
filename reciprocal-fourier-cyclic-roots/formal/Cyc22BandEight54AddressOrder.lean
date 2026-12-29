module

public import Cyc22BandEight54Address
import Mathlib.Order.Fin.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

private def entry (l : Fin 302) : Prop :=
  weight (address l) = ladder l ∧
  (l.val < 301 →
    stamp (address l) < stamp (address ⟨(l.val+1)%302,Nat.mod_lt _ (by decide)⟩))

private instance dec (l : Fin 302) : Decidable (entry l) := by
  unfold entry
  infer_instance

private theorem read00 : ∀ j, entry (slot 0 j) := by decide
private theorem read01 : ∀ j, entry (slot 1 j) := by decide
private theorem read02 : ∀ j, entry (slot 2 j) := by decide
private theorem read03 : ∀ j, entry (slot 3 j) := by decide
private theorem read04 : ∀ j, entry (slot 4 j) := by decide
private theorem read05 : ∀ j, entry (slot 5 j) := by decide
private theorem read06 : ∀ j, entry (slot 6 j) := by decide
private theorem read07 : ∀ j, entry (slot 7 j) := by decide
private theorem read08 : ∀ j, entry (slot 8 j) := by decide
private theorem read09 : ∀ j, entry (slot 9 j) := by decide
private theorem read10 : ∀ j, entry (slot 10 j) := by decide
private theorem read11 : ∀ j, entry (slot 11 j) := by decide
private theorem read12 : ∀ j, entry (slot 12 j) := by decide
private theorem read13 : ∀ j, entry (slot 13 j) := by decide
private theorem read14 : ∀ j, entry (slot 14 j) := by decide

private theorem checked : ∀ l, entry l := by
  apply blocks
  · intro i
    fin_cases i
    · exact read00
    · exact read01
    · exact read02
    · exact read03
    · exact read04
    · exact read05
    · exact read06
    · exact read07
    · exact read08
    · exact read09
    · exact read10
    · exact read11
    · exact read12
    · exact read13
    · exact read14
  · decide
  · decide

theorem weight_read (l : Fin 302) : weight (address l) = ladder l := (checked l).1

theorem address_injective : Function.Injective address := by
  have h : StrictMono (fun l => stamp (address l)) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have e := (checked i.castSucc).2 i.isLt
    have ne : (⟨(i.castSucc.val+1)%302,Nat.mod_lt _ (by decide)⟩ : Fin 302) = i.succ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
    rw [ne] at e
    exact e
  exact fun _ _ he => h.injective (congrArg stamp he)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
