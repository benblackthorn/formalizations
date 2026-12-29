module

public import Cyc22DigitsLabelCentralFlatJetDuoCovered
import Mathlib.Tactic.IntervalCases

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

/-- The two common-mean triples have just four placements
up to one row map and simultaneous paired complement. -/
@[expose] def firstRow (i : Fin 4) : Labels :=
  match i.val with
  | 0 => straight 5
  | 1 => straight 4
  | _ => skewBase

/-- Second label triple assigned to a row model. -/
@[expose] def lastRow (i : Fin 4) : Labels :=
  match i.val with
  | 2 => changeThree 0 5 skewBase
  | 3 => -skewBase
  | _ => skewBase

theorem pair_rows (i : Fin 4) :
    Clean (firstRow i) ∧ Clean (lastRow i) ∧
    mean (firstRow i) = 0 ∧ mean (lastRow i) = 0 ∧
    (cub (firstRow i) ≠ 0 ∨ cub (lastRow i) ≠ 0) := by
  fin_cases i <;> decide

/-- Joint affine equivalence of the two sets of row labels. -/
abbrev Aligned (y t l w : Labels) : Prop :=
  ∃ s a : F, a ≠ 0 ∧ Sites y = Sites (changeThree s a l) ∧
    Sites t = Sites (changeThree s a w)

/-- Alignment with one of the four specified row models. -/
abbrev RowChoice (y t : Labels) : Prop :=
  ∃ i : Fin 4, Aligned y t (firstRow i) (lastRow i) ∨
    Aligned t y (firstRow i) (lastRow i)

theorem RowChoice.rev (h : RowChoice y t) : RowChoice t y := by
  obtain ⟨i,hs⟩ := h
  exact ⟨i,hs.symm⟩

theorem pair_pull {s a : F} {l w : Labels} (ha : a ≠ 0)
    (hy : Sites y = Sites (changeThree s a l)) (ht : Sites t = Sites (changeThree s a w))
    (hd : Disjoint (Sites y) (Sites t)) : Disjoint (Sites l) (Sites w) := by
  rw [hy,ht,coordinate_sites,coordinate_sites] at hd
  exact Finset.disjoint_left.mpr (fun _ hl hw => Finset.disjoint_left.mp hd
    ((change_mem s ha).mpr hl) ((change_mem s ha).mpr hw))

theorem pair_ratio {s a r : F} {l : Labels} (ha : a ≠ 0) :
    Sites (changeThree s r l) = Sites (changeThree s a (changeThree 0 (r/a) l)) := by
  rw [coordinate_twice,mul_zero,add_zero,mul_comm a,div_mul_cancel₀ _ ha]

theorem straight_ratios (d : F) :
    d ≠ 0 → Disjoint (Sites (changeThree 0 d (straight 1))) (Sites skewBase) →
      Sites (changeThree 0 d (straight 1)) = Sites (straight 5) ∨
      Sites (changeThree 0 d (straight 1)) = Sites (straight 4) := by
  have hl := ZMod.val_lt d
  rw [← ZMod.natCast_zmod_val d]
  generalize d.val = n at hl ⊢
  interval_cases n <;> decide

theorem skew_ratios (d : F) :
    d ≠ 0 → Disjoint (Sites skewBase) (Sites (changeThree 0 d skewBase)) →
      d = 5 ∨ d = 9 ∨ d = -1 := by
  have hl := ZMod.val_lt d
  rw [← ZMod.natCast_zmod_val d]
  generalize d.val = n at hl ⊢
  interval_cases n <;> decide

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
