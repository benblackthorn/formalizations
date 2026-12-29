module

public import Cyc22SquareTenPower

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
namespace Residue

theorem step_card {A : Finset Z} {a : Z} {n : ℕ} (P : Finset Z → Prop)
    (take : ∀ S ∈ A.powersetCard n, P (insert a S))
    (skip : ∀ S ∈ A.powersetCard (n+1), P S) :
    ∀ S ∈ (insert a A).powersetCard (n+1), P S := by
  intro S h
  obtain ⟨sub,size⟩ := Finset.mem_powersetCard.mp h
  by_cases ha : a ∈ S
  · rw [← Finset.insert_erase ha]
    refine take _ (Finset.mem_powersetCard.mpr ⟨?_,?_⟩)
    · intro i hi
      have t := Finset.mem_erase.mp hi
      exact (Finset.mem_insert.mp (sub t.2)).resolve_left t.1
    · rw [Finset.card_erase_of_mem ha,size,Nat.add_sub_cancel]
  · refine skip S (Finset.mem_powersetCard.mpr ⟨?_,size⟩)
    intro i hi
    exact (Finset.mem_insert.mp (sub hi)).resolve_left (fun eq => ha (eq ▸ hi))

/-- Eight residue positions from three through ten. -/
def tail8 : Finset Z := {3,4,5,6,7,8,9,10}

theorem first_two : units11 = insert 1 (insert 2 tail8) := by decide

/-- Restriction of sets passing the five-moment test to the two quadratic classes. -/
@[expose] def onlyClasses (S : Finset Z) : Prop := passes5 S = true → S=pos11 ∨ S=neg11

/-- Split at four units first. No leaf tests more than twenty subsets. -/
private theorem check_four (P : Finset Z → Prop)
    (s1111 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 0,
      P (insert 1 (insert 2 (insert 3 (insert 4 T)))))
    (s1110 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 1, P (insert 1 (insert 2 (insert 3 T))))
    (s1101 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 1, P (insert 1 (insert 2 (insert 4 T))))
    (s1100 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2, P (insert 1 (insert 2 T)))
    (s1011 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 1, P (insert 1 (insert 3 (insert 4 T))))
    (s1010 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2, P (insert 1 (insert 3 T)))
    (s1001 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2, P (insert 1 (insert 4 T)))
    (s1000 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3, P (insert 1 T))
    (s0111 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 1, P (insert 2 (insert 3 (insert 4 T))))
    (s0110 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2, P (insert 2 (insert 3 T)))
    (s0101 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2, P (insert 2 (insert 4 T)))
    (s0100 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3, P (insert 2 T))
    (s0011 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2, P (insert 3 (insert 4 T)))
    (s0010 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3, P (insert 3 T))
    (s0001 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3, P (insert 4 T))
    (s0000 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 4, P T) :
    ∀ T ∈ units11.powersetCard 4, P T := by
  rw [first_two]
  exact
    (step_card (a := 1) (n := 3) (fun T => P T)
    (step_card (a := 2) (n := 2) (fun T => P (insert 1 T))
        (step_card (a := 3) (n := 1) (fun T => P (insert 1 (insert 2 T)))
            (step_card (a := 4) (n := 0) (fun T => P (insert 1 (insert 2 (insert 3 T))))
                s1111
                s1110)
            (step_card (a := 4) (n := 1) (fun T => P (insert 1 (insert 2 T)))
                s1101
                s1100))
        (step_card (a := 3) (n := 2) (fun T => P (insert 1 T))
            (step_card (a := 4) (n := 1) (fun T => P (insert 1 (insert 3 T)))
                s1011
                s1010)
            (step_card (a := 4) (n := 2) (fun T => P (insert 1 T))
                s1001
                s1000)))
    (step_card (a := 2) (n := 3) (fun T => P T)
        (step_card (a := 3) (n := 2) (fun T => P (insert 2 T))
            (step_card (a := 4) (n := 1) (fun T => P (insert 2 (insert 3 T)))
                s0111
                s0110)
            (step_card (a := 4) (n := 2) (fun T => P (insert 2 T))
                s0101
                s0100))
        (step_card (a := 3) (n := 3) (fun T => P T)
            (step_card (a := 4) (n := 2) (fun T => P (insert 3 T))
                s0011
                s0010)
            (step_card (a := 4) (n := 3) (fun T => P T)
                s0001
                s0000))))

private theorem check_five (P : Finset Z → Prop)
    (s1111 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 1,
      P (insert 1 (insert 2 (insert 3 (insert 4 T)))))
    (s1110 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2, P (insert 1 (insert 2 (insert 3 T))))
    (s1101 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2, P (insert 1 (insert 2 (insert 4 T))))
    (s1100 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3, P (insert 1 (insert 2 T)))
    (s1011 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2, P (insert 1 (insert 3 (insert 4 T))))
    (s1010 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3, P (insert 1 (insert 3 T)))
    (s1001 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3, P (insert 1 (insert 4 T)))
    (s1000 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 4, P (insert 1 T))
    (s0111 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2, P (insert 2 (insert 3 (insert 4 T))))
    (s0110 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3, P (insert 2 (insert 3 T)))
    (s0101 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3, P (insert 2 (insert 4 T)))
    (s0100 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 4, P (insert 2 T))
    (s0011 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3, P (insert 3 (insert 4 T)))
    (s0010 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 4, P (insert 3 T))
    (s0001 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 4, P (insert 4 T))
    (s0000 : ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 5, P T) :
    ∀ T ∈ units11.powersetCard 5, P T := by
  rw [first_two]
  exact
    (step_card (a := 1) (n := 4) (fun T => P T)
    (step_card (a := 2) (n := 3) (fun T => P (insert 1 T))
        (step_card (a := 3) (n := 2) (fun T => P (insert 1 (insert 2 T)))
            (step_card (a := 4) (n := 1) (fun T => P (insert 1 (insert 2 (insert 3 T))))
                s1111
                s1110)
            (step_card (a := 4) (n := 2) (fun T => P (insert 1 (insert 2 T)))
                s1101
                s1100))
        (step_card (a := 3) (n := 3) (fun T => P (insert 1 T))
            (step_card (a := 4) (n := 2) (fun T => P (insert 1 (insert 3 T)))
                s1011
                s1010)
            (step_card (a := 4) (n := 3) (fun T => P (insert 1 T))
                s1001
                s1000)))
    (step_card (a := 2) (n := 4) (fun T => P T)
        (step_card (a := 3) (n := 3) (fun T => P (insert 2 T))
            (step_card (a := 4) (n := 2) (fun T => P (insert 2 (insert 3 T)))
                s0111
                s0110)
            (step_card (a := 4) (n := 3) (fun T => P (insert 2 T))
                s0101
                s0100))
        (step_card (a := 3) (n := 4) (fun T => P T)
            (step_card (a := 4) (n := 3) (fun T => P (insert 3 T))
                s0011
                s0010)
            (step_card (a := 4) (n := 4) (fun T => P T)
                s0001
                s0000))))

/-- Quantify over the selected subsets, so a check visits only this leaf. -/
theorem check_leaf {A : Finset (Finset Z)} {P : Finset Z → Prop}
    (h : ∀ T : ↥A, P T.val) : ∀ T ∈ A, P T :=
  fun T mem => h ⟨T,mem⟩

private theorem guard4_1111 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 0,
      passes4 (insert 1 (insert 2 (insert 3 (insert 4 T)))) ≠ true := by
  apply check_leaf
  decide +kernel

private theorem guard4_1110 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 1,
      passes4 (insert 1 (insert 2 (insert 3 T))) ≠ true := by
  apply check_leaf
  decide +kernel

private theorem guard4_1101 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 1,
      passes4 (insert 1 (insert 2 (insert 4 T))) ≠ true := by
  apply check_leaf
  decide +kernel

private theorem guard4_1100 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2,
      passes4 (insert 1 (insert 2 T)) ≠ true := by
  apply check_leaf
  decide +kernel

private theorem guard4_1011 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 1,
      passes4 (insert 1 (insert 3 (insert 4 T))) ≠ true := by
  apply check_leaf
  decide +kernel

private theorem guard4_1010 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2,
      passes4 (insert 1 (insert 3 T)) ≠ true := by
  apply check_leaf
  decide +kernel

private theorem guard4_1001 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2,
      passes4 (insert 1 (insert 4 T)) ≠ true := by
  apply check_leaf
  decide +kernel

private theorem guard4_1000 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3,
      passes4 (insert 1 T) ≠ true := by
  apply check_leaf
  decide +kernel

private theorem guard4_0111 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 1,
      passes4 (insert 2 (insert 3 (insert 4 T))) ≠ true := by
  apply check_leaf
  decide +kernel

private theorem guard4_0110 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2,
      passes4 (insert 2 (insert 3 T)) ≠ true := by
  apply check_leaf
  decide +kernel

private theorem guard4_0101 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2,
      passes4 (insert 2 (insert 4 T)) ≠ true := by
  apply check_leaf
  decide +kernel

private theorem guard4_0100 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3,
      passes4 (insert 2 T) ≠ true := by
  apply check_leaf
  decide +kernel

private theorem guard4_0011 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2,
      passes4 (insert 3 (insert 4 T)) ≠ true := by
  apply check_leaf
  decide +kernel

private theorem guard4_0010 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3,
      passes4 (insert 3 T) ≠ true := by
  apply check_leaf
  decide +kernel

private theorem guard4_0001 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3,
      passes4 (insert 4 T) ≠ true := by
  apply check_leaf
  decide +kernel

private theorem guard4_0000 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 4,
      passes4 T ≠ true := by
  apply check_leaf
  decide +kernel

theorem four_guard : ∀ S ∈ units11.powersetCard 4, passes4 S ≠ true :=
  check_four (fun S => passes4 S ≠ true)
    guard4_1111 guard4_1110 guard4_1101 guard4_1100
    guard4_1011 guard4_1010 guard4_1001 guard4_1000
    guard4_0111 guard4_0110 guard4_0101 guard4_0100
    guard4_0011 guard4_0010 guard4_0001 guard4_0000

private theorem guard5_1111 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 1,
      onlyClasses (insert 1 (insert 2 (insert 3 (insert 4 T)))) := by
  apply check_leaf
  unfold onlyClasses
  decide +kernel

private theorem guard5_1110 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2,
      onlyClasses (insert 1 (insert 2 (insert 3 T))) := by
  apply check_leaf
  unfold onlyClasses
  decide +kernel

private theorem guard5_1101 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2,
      onlyClasses (insert 1 (insert 2 (insert 4 T))) := by
  apply check_leaf
  unfold onlyClasses
  decide +kernel

private theorem guard5_1100 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3,
      onlyClasses (insert 1 (insert 2 T)) := by
  apply check_leaf
  unfold onlyClasses
  decide +kernel

private theorem guard5_1011 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2,
      onlyClasses (insert 1 (insert 3 (insert 4 T))) := by
  apply check_leaf
  unfold onlyClasses
  decide +kernel

private theorem guard5_1010 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3,
      onlyClasses (insert 1 (insert 3 T)) := by
  apply check_leaf
  unfold onlyClasses
  decide +kernel

private theorem guard5_1001 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3,
      onlyClasses (insert 1 (insert 4 T)) := by
  apply check_leaf
  unfold onlyClasses
  decide +kernel

private theorem guard5_1000 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 4,
      onlyClasses (insert 1 T) := by
  apply check_leaf
  unfold onlyClasses
  decide +kernel

private theorem guard5_0111 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 2,
      onlyClasses (insert 2 (insert 3 (insert 4 T))) := by
  apply check_leaf
  unfold onlyClasses
  decide +kernel

private theorem guard5_0110 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3,
      onlyClasses (insert 2 (insert 3 T)) := by
  apply check_leaf
  unfold onlyClasses
  decide +kernel

private theorem guard5_0101 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3,
      onlyClasses (insert 2 (insert 4 T)) := by
  apply check_leaf
  unfold onlyClasses
  decide +kernel

private theorem guard5_0100 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 4,
      onlyClasses (insert 2 T) := by
  apply check_leaf
  unfold onlyClasses
  decide +kernel

private theorem guard5_0011 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 3,
      onlyClasses (insert 3 (insert 4 T)) := by
  apply check_leaf
  unfold onlyClasses
  decide +kernel

private theorem guard5_0010 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 4,
      onlyClasses (insert 3 T) := by
  apply check_leaf
  unfold onlyClasses
  decide +kernel

private theorem guard5_0001 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 4,
      onlyClasses (insert 4 T) := by
  apply check_leaf
  unfold onlyClasses
  decide +kernel

private theorem guard5_0000 :
    ∀ T ∈ ({5,6,7,8,9,10} : Finset Z).powersetCard 5,
      onlyClasses T := by
  apply check_leaf
  unfold onlyClasses
  decide +kernel

theorem five_guard : ∀ S ∈ units11.powersetCard 5, onlyClasses S :=
  check_five onlyClasses
    guard5_1111 guard5_1110 guard5_1101 guard5_1100
    guard5_1011 guard5_1010 guard5_1001 guard5_1000
    guard5_0111 guard5_0110 guard5_0101 guard5_0100
    guard5_0011 guard5_0010 guard5_0001 guard5_0000

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
