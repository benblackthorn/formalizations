module

public import Cyc22BandSevenMajorityFiveDictionary
public import Cyc22BandSevenMajorityFiveColumns
public import Cyc22BandEight64NoHoleRowMount

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (evenDict evenDict_valid mount)

/-- The guard checks the three *literal* minority slots. -/
@[expose] def guard (i j : Fin 30) : Prop :=
  (evenDict i ∩ shortDict j).card ≤ 1 ∧
  onLine (evenDict i) (threeTuple j 0) (threeTuple j 1) (threeTuple j 2) = 0

private instance guard_dec (i j : Fin 30) : Decidable (guard i j) := by
  unfold guard
  infer_instance

private def lookup : Fin 30 → Fin 30 → ℕ :=
  ![![0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,23,0,0,0,0,1,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,18,0,0,0,0,0,0,34,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,17,0,0,0,0,0,0,0,0,45,0,0,0,0,56,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,67,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,78,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,89,0,0,0],
    ![0,0,0,0,0,0,0,0,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,20,0,0,0,0,0,0,0,100,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,122,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,133,0,0,0,0,111],
    ![0,0,0,375,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,144,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,166,0,0,0,0,175,0,0,0,0,0,0,0,0,155,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,169,0,0,0,0,172,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,125,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,177,0,0,0,0,188,0,0,0,0],
    ![0,379,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,199,0,0,0,0],
    ![130,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,210,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,127,0,0,0,0,0,0,0,0,0,0,0,0,221,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,232,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,168,0,0,0,0,173,0,0,0,0,0,0,243,0,0,0,0,0,0,0,0,0,0,0],
    ![123,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,376,0,0,0,0,0,0,0,0,0,0,0,0,254,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,167,0,0,0,0,174,0,0,0,0,0,0,0,0,0,0,0,276,0,0,0,0,265,0,0],
    ![0,0,0,129,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,298,0,0,0,0,287,0],
    ![0,0,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,124,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,320,0,0,0,0,309,0],
    ![0,0,0,0,378,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,342,0,0,0,0,331],
    ![377,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,353,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,171,0,0,0,0,170,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,131,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,364]]

private def index (i j : Fin 30) : Fin 35 :=
  ⟨lookup i j / 11 % 35,Nat.mod_lt _ (by decide)⟩

private def factor (i j : Fin 30) : F₁₁ := (lookup i j : F₁₁)

private def checked (i j : Fin 30) : Prop :=
  guard i j → factor i j ≠ 0 ∧
    evenDict i = mount 0 (factor i j) (left (index i j)) ∧
    shortDict j = mount 0 (factor i j) (right (index i j))

private instance checked_dec (i j : Fin 30) : Decidable (checked i j) := by
  unfold checked
  infer_instance

private theorem table00 : ∀ j, checked 0 j := by decide
private theorem table01 : ∀ j, checked 1 j := by decide
private theorem table02 : ∀ j, checked 2 j := by decide
private theorem table03 : ∀ j, checked 3 j := by decide
private theorem table04 : ∀ j, checked 4 j := by decide
private theorem table05 : ∀ j, checked 5 j := by decide
private theorem table06 : ∀ j, checked 6 j := by decide
private theorem table07 : ∀ j, checked 7 j := by decide
private theorem table08 : ∀ j, checked 8 j := by decide
private theorem table09 : ∀ j, checked 9 j := by decide
private theorem table10 : ∀ j, checked 10 j := by decide
private theorem table11 : ∀ j, checked 11 j := by decide
private theorem table12 : ∀ j, checked 12 j := by decide
private theorem table13 : ∀ j, checked 13 j := by decide
private theorem table14 : ∀ j, checked 14 j := by decide
private theorem table15 : ∀ j, checked 15 j := by decide
private theorem table16 : ∀ j, checked 16 j := by decide
private theorem table17 : ∀ j, checked 17 j := by decide
private theorem table18 : ∀ j, checked 18 j := by decide
private theorem table19 : ∀ j, checked 19 j := by decide
private theorem table20 : ∀ j, checked 20 j := by decide
private theorem table21 : ∀ j, checked 21 j := by decide
private theorem table22 : ∀ j, checked 22 j := by decide
private theorem table23 : ∀ j, checked 23 j := by decide
private theorem table24 : ∀ j, checked 24 j := by decide
private theorem table25 : ∀ j, checked 25 j := by decide
private theorem table26 : ∀ j, checked 26 j := by decide
private theorem table27 : ∀ j, checked 27 j := by decide
private theorem table28 : ∀ j, checked 28 j := by decide
private theorem table29 : ∀ j, checked 29 j := by decide

private theorem table (i : Fin 30) : ∀ j, checked i j := by
  fin_cases i
  · exact table00
  · exact table01
  · exact table02
  · exact table03
  · exact table04
  · exact table05
  · exact table06
  · exact table07
  · exact table08
  · exact table09
  · exact table10
  · exact table11
  · exact table12
  · exact table13
  · exact table14
  · exact table15
  · exact table16
  · exact table17
  · exact table18
  · exact table19
  · exact table20
  · exact table21
  · exact table22
  · exact table23
  · exact table24
  · exact table25
  · exact table26
  · exact table27
  · exact table28
  · exact table29

/-- First a complete signed pencil obstruction on both original layers;
only then the 35 orbit addresses. A zero hinge alone does not prove
singularity of the physical matrix. -/
theorem orbit_of_zero {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) (r : Fin 462)
    (i j : Fin 30) (room : (evenDict i ∩ shortDict j).card ≤ 1)
    (hz : (bank ξ (rowExponents r) (originalColumn i j)).det = 0) :
    ∃ k : Fin 35, ∃ d : F₁₁, d ≠ 0 ∧
      evenDict i = mount 0 d (left k) ∧ shortDict j = mount 0 d (right k) := by
  have lead := leading_zero hξ _ _ (long_inj r) (short_inj r) (original_lt i j) hz
  have hp := congrArg Finset.card (original_pos i j)
  have hn := congrArg Finset.card (original_neg i j)
  have mem (l : Fin 3) : (threeTuple j l : F₁₁) ∈ negKeys (originalColumn i j) := by
    rw [original_neg]
    exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩
  have eq := onLine_of_leading (originalColumn i j) (hp.trans (evenDict_valid i).1)
    (hn.trans (shortDict_size j)) lead (mem 0) (mem 1) (mem 2)
  rw [original_pos] at eq
  exact ⟨index i j,factor i j,table i j ⟨room,eq⟩⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
