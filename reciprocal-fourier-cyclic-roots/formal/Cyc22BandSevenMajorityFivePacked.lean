module

public import Cyc22BandSevenMajorityFiveAddress
public import Cyc22BandEight64NoHoleRowMount
import Mathlib.Order.Fin.Basic

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

open BandEight.NoHole64 (mount sectionSteps)

/-- The row address is fixed when replacing a slope by its negative.
Only the last column shape (index 34) has this symmetry. -/
@[expose] def liftTable : Fin 26 → Fin 10 → Fin 30 × K :=
  ![![(8,1),(15,2),(12,3),(14,5),(0,2),(4,4),(3,5),(1,2),(3,2),(0,3)],
    ![(4,6),(1,3),(4,1),(3,4),(0,6),(1,6),(3,1),(4,3),(0,7),(1,7)],
    ![(0,1),(4,2),(3,8),(1,1),(12,2),(15,5),(14,7),(8,8),(15,1),(8,6)],
    ![(12,7),(14,8),(8,3),(14,4),(15,6),(12,9),(14,1),(12,5),(15,7),(8,9)],
    ![(3,6),(4,7),(0,9),(1,9),(12,1),(8,4),(15,8),(14,9),(4,5),(0,8)],
    ![(3,9),(1,8),(14,3),(12,4),(8,5),(15,10),(8,2),(15,4),(12,6),(14,10)],
    ![(14,2),(15,3),(8,7),(12,10),(0,5),(3,7),(4,10),(1,5),(0,4),(4,8)],
    ![(3,10),(1,4),(3,3),(4,9),(0,10),(1,10),(14,6),(12,8),(15,9),(8,10)],
    ![(16,8),(21,10),(5,9),(2,2),(6,7),(6,5),(5,8),(2,3),(5,5),(2,6)],
    ![(6,10),(6,8),(2,7),(5,4),(10,5),(10,6),(5,10),(6,9),(2,1),(9,8)],
    ![(13,6),(13,5),(9,3),(13,8),(9,4),(9,7),(13,3),(21,3),(16,9),(16,4)],
    ![(21,5),(21,8),(16,2),(10,9),(10,2),(13,4),(9,2),(13,7),(9,9),(16,6)],
    ![(21,2),(2,9),(6,4),(5,2),(10,8),(10,3),(21,7),(16,10),(2,8),(6,6)],
    ![(5,3),(21,6),(16,7),(21,9),(16,5),(13,1),(9,5),(9,6),(13,10),(16,1)],
    ![(21,4),(10,7),(10,4),(2,5),(6,1),(5,6),(10,10),(10,1),(5,7),(2,4)],
    ![(6,3),(9,10),(13,2),(13,9),(9,1),(6,2),(2,10),(5,1),(16,3),(21,1)],
    ![(19,4),(20,1),(20,10),(20,6),(20,5),(19,10),(19,2),(19,1),(20,3),(20,8)],
    ![(19,3),(19,5),(19,9),(19,8),(20,2),(20,9),(19,6),(20,4),(20,7),(19,7)],
    ![(7,1),(11,6),(11,5),(7,8),(7,6),(7,3),(11,2),(11,9),(7,9),(11,3)],
    ![(11,8),(7,4),(7,5),(7,2),(7,7),(11,4),(11,7),(11,1),(11,10),(7,10)],
    ![(22,3),(22,4),(22,2),(22,5),(22,1),(17,9),(17,2),(17,3),(17,8),(17,10)],
    ![(17,1),(17,6),(17,5),(17,7),(17,4),(23,3),(23,4),(23,2),(23,5),(23,1)],
    ![(24,3),(24,4),(24,2),(24,5),(24,1),(25,3),(25,4),(25,2),(25,5),(25,1)],
    ![(26,3),(26,4),(26,2),(26,5),(26,1),(27,3),(27,4),(27,2),(27,5),(27,1)],
    ![(18,9),(18,2),(18,3),(18,8),(18,10),(18,1),(18,6),(18,5),(18,7),(18,4)],
    ![(28,3),(28,4),(28,2),(28,5),(28,1),(29,3),(29,4),(29,2),(29,5),(29,1)]]

/-- Lift entry read from a table with ten entries per block. -/
@[expose] def pack (i : Fin 260) : Fin 30 × K :=
  liftTable ⟨i.val/10,by omega⟩ ⟨i.val%10,by omega⟩

/-- Address stored in the lift entry. -/
abbrev label (i : Fin 260) := (pack i).1
/-- Scale stored in the lift entry. -/
abbrev slope (i : Fin 260) := (pack i).2
/-- Column representative indexed by the lifted address. -/
abbrev cid (i : Fin 260) := (address (label i)).1
/-- Row representative indexed by the lifted address. -/
abbrev rid (i : Fin 260) := (address (label i)).2
/-- Positive layer dilated by the lift slope. -/
abbrev posLayer (i : Fin 260) := mount 0 (slope i) (left (cid i))
/-- Negative layer dilated by the lift slope. -/
abbrev negLayer (i : Fin 260) := mount 0 (slope i) (right (cid i))

private def code (S : Finset K) : ℕ := ∑ x ∈ S,2^x.val

private def lexKey (i : Fin 260) : ℕ :=
  (rid i).val * 4194304 + code (posLayer i) * 2048 + code (negLayer i)

private def valid (i : Fin 260) : Prop :=
  slope i ≠ 0 ∧ (cid i = 34 → slope i ∈ sectionSteps) ∧
    (i.val < 259 → lexKey i < lexKey (i+1))

private instance valid_dec (i : Fin 260) : Decidable (valid i) := by
  unfold valid
  infer_instance

private def ticketAt (i : Fin 26) (j : Fin 10) : Fin 260 :=
  ⟨10*i.val+j.val,by omega⟩

private theorem tested00 : ∀ j, valid (ticketAt 0 j) := by decide
private theorem tested01 : ∀ j, valid (ticketAt 1 j) := by decide
private theorem tested02 : ∀ j, valid (ticketAt 2 j) := by decide
private theorem tested03 : ∀ j, valid (ticketAt 3 j) := by decide
private theorem tested04 : ∀ j, valid (ticketAt 4 j) := by decide
private theorem tested05 : ∀ j, valid (ticketAt 5 j) := by decide
private theorem tested06 : ∀ j, valid (ticketAt 6 j) := by decide
private theorem tested07 : ∀ j, valid (ticketAt 7 j) := by decide
private theorem tested08 : ∀ j, valid (ticketAt 8 j) := by decide
private theorem tested09 : ∀ j, valid (ticketAt 9 j) := by decide
private theorem tested10 : ∀ j, valid (ticketAt 10 j) := by decide
private theorem tested11 : ∀ j, valid (ticketAt 11 j) := by decide
private theorem tested12 : ∀ j, valid (ticketAt 12 j) := by decide
private theorem tested13 : ∀ j, valid (ticketAt 13 j) := by decide
private theorem tested14 : ∀ j, valid (ticketAt 14 j) := by decide
private theorem tested15 : ∀ j, valid (ticketAt 15 j) := by decide
private theorem tested16 : ∀ j, valid (ticketAt 16 j) := by decide
private theorem tested17 : ∀ j, valid (ticketAt 17 j) := by decide
private theorem tested18 : ∀ j, valid (ticketAt 18 j) := by decide
private theorem tested19 : ∀ j, valid (ticketAt 19 j) := by decide
private theorem tested20 : ∀ j, valid (ticketAt 20 j) := by decide
private theorem tested21 : ∀ j, valid (ticketAt 21 j) := by decide
private theorem tested22 : ∀ j, valid (ticketAt 22 j) := by decide
private theorem tested23 : ∀ j, valid (ticketAt 23 j) := by decide
private theorem tested24 : ∀ j, valid (ticketAt 24 j) := by decide
private theorem tested25 : ∀ j, valid (ticketAt 25 j) := by decide

private theorem tested (i : Fin 26) : ∀ j, valid (ticketAt i j) := by
  fin_cases i
  · exact tested00
  · exact tested01
  · exact tested02
  · exact tested03
  · exact tested04
  · exact tested05
  · exact tested06
  · exact tested07
  · exact tested08
  · exact tested09
  · exact tested10
  · exact tested11
  · exact tested12
  · exact tested13
  · exact tested14
  · exact tested15
  · exact tested16
  · exact tested17
  · exact tested18
  · exact tested19
  · exact tested20
  · exact tested21
  · exact tested22
  · exact tested23
  · exact tested24
  · exact tested25

private theorem all_valid (i : Fin 260) : valid i := by
  let a : Fin 26 := ⟨i.val/10,by omega⟩
  let b : Fin 10 := ⟨i.val%10,by omega⟩
  have eq : ticketAt a b = i := by
    apply Fin.ext
    change 10*(i.val/10)+i.val%10 = i.val
    rw [add_comm,Nat.mod_add_div]
  rw [← eq]
  exact tested a b

theorem slope_ne (i : Fin 260) : slope i ≠ 0 := (all_valid i).1

/-- Strict sorting is used only in the easy direction: equal literal
layers and row labels have equal keys. No hash injectivity assumption. -/
theorem packed_injective {i j : Fin 260} (r : rid i = rid j)
    (p : posLayer i = posLayer j) (n : negLayer i = negLayer j) : i = j := by
  have mono : StrictMono lexKey := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro t
    have h := (all_valid t.castSucc).2.2 t.isLt
    have e : t.castSucc + 1 = t.succ := by
      apply Fin.ext
      change (t.val+1)%260 = t.val+1
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ t.isLt)
    rw [e] at h
    exact h
  apply mono.injective
  unfold lexKey
  rw [r,p,n]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
