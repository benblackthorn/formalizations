module

public import BHFifthShapes

import BHFifthCases
import BHFifthChange
import BHFifthMoments
import BHFifthTrace
import BHP12DecoderCertify

/-! Each witness gives the source representative, the affine map of
block indices and the affine map of inputs before inverting block zero.
The five by five tests recover the separate affine output scalings. -/

public section

namespace Butson.Fifth.Arrangement

open DirectionLaw DirectionLaw.Optimizer DirectionLaw.Optimizer.Decoder
open Equiv
local notation "Z" => ZMod 5

noncomputable section

private structure Witness where
  sourceId : Option Test
  scale : Z
  shift : Z
  slope : Z
  start : Z

private def swapSeed := Witness.mk none
private def aabab := Witness.mk (some .aabab)
private def aaabc := Witness.mk (some .aaabc)
private def abccb := Witness.mk (some .abccb)
private def abbcc := Witness.mk (some .abbcc)
private def bacea := Witness.mk (some .bacea)
private def bacfa := Witness.mk (some .bacfa)
private def bcdfe := Witness.mk (some .bcdfe)
private def bcdef := Witness.mk (some .bcdef)

private def choose6 {α : Type} (a b c d e f : α) (i : Fin 6) : α :=
  if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then d else if i=4 then e else f

private def line0 (y z : Fin 6) : Witness :=
  choose6
    (choose6 (swapSeed 1 0 1 2) (aabab 1 3 1 0) (aaabc 2 1 1 0)
             (aaabc 2 1 3 3) (aaabc 2 1 2 4) (aaabc 2 1 4 2) z)
    (choose6 (aabab 1 1 1 0) (aabab 1 2 1 0) (abbcc 2 2 3 1)
             (abbcc 2 2 4 0) (abbcc 2 2 1 3) (abbcc 2 2 2 2) z)
    (choose6 (aaabc 2 2 4 1) (abbcc 2 4 2 0) (abccb 1 4 2 4)
             (bacfa 4 1 3 3) (bacfa 1 4 1 0) (bacea 1 4 1 0) z)
    (choose6 (aaabc 2 2 2 3) (abbcc 2 4 1 1) (bacfa 1 4 3 3)
             (abccb 1 4 1 0) (bacea 1 4 3 3) (bacfa 4 1 4 2) z)
    (choose6 (aaabc 2 2 3 2) (abbcc 2 4 4 3) (bacfa 4 1 1 0)
             (bacea 1 4 2 4) (abccb 1 4 4 2) (bacfa 1 4 2 4) z)
    (choose6 (aaabc 2 2 1 4) (abbcc 2 4 3 4) (bacea 1 4 4 2)
             (bacfa 1 4 4 2) (bacfa 4 1 2 4) (abccb 1 4 3 3) z)
    y

private def line1 (y z : Fin 6) : Witness :=
  choose6
    (choose6 (aabab 2 0 1 0) (aabab 1 4 1 0) (abccb 1 1 3 1)
             (abccb 1 1 4 0) (abccb 1 1 1 3) (abccb 1 1 2 2) z)
    (choose6 (aabab 2 4 1 0) (swapSeed 1 1 1 2) (aaabc 1 4 3 2)
             (aaabc 1 4 4 1) (aaabc 1 4 1 4) (aaabc 1 4 2 3) z)
    (choose6 (abbcc 1 2 3 1) (aaabc 2 3 2 4) (abbcc 1 0 1 0)
             (bacea 2 2 4 1) (bacfa 2 2 1 4) (bacfa 3 3 1 2) z)
    (choose6 (abbcc 1 2 4 0) (aaabc 2 3 1 0) (bacfa 2 2 3 2)
             (abbcc 1 0 3 3) (bacfa 3 3 3 0) (bacea 2 2 2 3) z)
    (choose6 (abbcc 1 2 1 3) (aaabc 2 3 4 2) (bacea 2 2 3 2)
             (bacfa 3 3 2 1) (abbcc 1 0 2 4) (bacfa 2 2 2 3) z)
    (choose6 (abbcc 1 2 2 2) (aaabc 2 3 3 3) (bacfa 3 3 4 4)
             (bacfa 2 2 4 1) (bacea 2 2 1 4) (abbcc 1 0 4 2) z)
    y

private def line2 (y z : Fin 6) : Witness :=
  choose6
    (choose6 (aaabc 1 2 1 0) (abbcc 2 1 3 1) (abbcc 2 3 3 2)
             (bacfa 1 1 2 3) (bacea 1 1 3 2) (bacfa 4 4 3 0) z)
    (choose6 (abccb 1 3 2 0) (aaabc 2 4 3 2) (abbcc 2 0 1 0)
             (bacfa 4 2 3 2) (bacea 1 3 1 3) (bacfa 1 3 4 4) z)
    (choose6 (abbcc 1 4 3 2) (abccb 1 0 1 0) (aaabc 1 3 3 1)
             (bacea 2 0 3 1) (bacfa 3 0 1 1) (bacfa 2 0 3 1) z)
    (choose6 (bacea 2 1 1 1) (bacfa 1 0 2 4) (bacfa 4 3 4 3)
             (bacea 2 3 2 1) (bcdef 1 1 2 1) (bcdef 1 3 2 3) z)
    (choose6 (bacfa 3 4 4 1) (bacfa 4 0 4 2) (bacfa 1 2 4 0)
             (bcdef 1 2 3 1) (bacfa 2 3 2 2) (bcdfe 1 0 4 0) z)
    (choose6 (bacfa 2 1 2 1) (bacea 1 0 2 4) (bacea 1 2 1 0)
             (bcdef 1 4 2 2) (bcdef 1 0 4 0) (bacfa 3 2 3 4) z)
    y

private def line3 (y z : Fin 6) : Witness :=
  choose6
    (choose6 (aaabc 1 2 3 3) (abbcc 2 1 4 0) (bacea 1 1 4 1)
             (abbcc 2 3 4 1) (bacfa 4 4 4 4) (bacfa 1 1 1 4) z)
    (choose6 (abccb 1 3 1 1) (aaabc 2 4 4 1) (bacea 1 3 3 1)
             (abbcc 2 0 3 3) (bacfa 1 3 2 1) (bacfa 4 2 4 1) z)
    (choose6 (bacfa 3 4 2 3) (bacfa 4 0 2 4) (bacfa 2 3 1 3)
             (bacfa 1 2 2 2) (bcdfe 1 0 2 2) (bcdef 1 2 4 0) z)
    (choose6 (abbcc 1 4 4 1) (abccb 1 0 3 3) (bacfa 3 0 3 4)
             (aaabc 1 3 4 0) (bacfa 2 0 4 0) (bacea 2 0 4 0) z)
    (choose6 (bacfa 2 1 1 2) (bacea 1 0 1 0) (bcdef 1 0 2 2)
             (bacea 1 2 3 3) (bacfa 3 2 4 3) (bcdef 1 4 1 3) z)
    (choose6 (bacea 2 1 3 4) (bacfa 1 0 1 0) (bcdef 1 1 1 2)
             (bacfa 4 3 2 0) (bcdef 1 3 1 4) (bacea 2 3 1 2) z)
    y

private def line4 (y z : Fin 6) : Witness :=
  choose6
    (choose6 (aaabc 1 2 2 4) (abbcc 2 1 1 3) (bacfa 1 1 4 1)
             (bacfa 4 4 1 2) (abbcc 2 3 1 4) (bacea 1 1 1 4) z)
    (choose6 (abccb 1 3 4 3) (aaabc 2 4 1 4) (bacfa 4 2 1 4)
             (bacfa 1 3 3 0) (abbcc 2 0 2 4) (bacea 1 3 2 2) z)
    (choose6 (bacea 2 1 2 0) (bacfa 1 0 4 2) (bacea 2 3 4 4)
             (bcdef 1 3 4 1) (bacfa 4 3 3 4) (bcdef 1 1 4 4) z)
    (choose6 (bacfa 2 1 4 4) (bacea 1 0 4 2) (bcdef 1 4 4 0)
             (bacfa 3 2 1 1) (bacea 1 2 2 4) (bcdef 1 0 3 1) z)
    (choose6 (abbcc 1 4 1 4) (abccb 1 0 2 4) (bacea 2 0 1 3)
             (bacfa 2 0 1 3) (aaabc 1 3 1 3) (bacfa 3 0 2 0) z)
    (choose6 (bacfa 3 4 3 2) (bacfa 4 0 3 3) (bcdef 1 2 1 3)
             (bcdfe 1 0 3 1) (bacfa 1 2 3 1) (bacfa 2 3 4 0) z)
    y

private def line5 (y z : Fin 6) : Witness :=
  choose6
    (choose6 (aaabc 1 2 4 2) (abbcc 2 1 2 2) (bacfa 4 4 2 1)
             (bacea 1 1 2 3) (bacfa 1 1 3 2) (abbcc 2 3 2 3) z)
    (choose6 (abccb 1 3 3 4) (aaabc 2 4 2 3) (bacfa 1 3 1 2)
             (bacea 1 3 4 0) (bacfa 4 2 2 3) (abbcc 2 0 4 2) z)
    (choose6 (bacfa 2 1 3 0) (bacea 1 0 3 3) (bacfa 3 2 2 0)
             (bcdef 1 0 1 3) (bcdef 1 4 3 1) (bacea 1 2 4 2) z)
    (choose6 (bacfa 3 4 1 4) (bacfa 4 0 1 0) (bcdfe 1 0 1 3)
             (bacfa 2 3 3 1) (bcdef 1 2 2 2) (bacfa 1 2 1 3) z)
    (choose6 (bacea 2 1 4 3) (bacfa 1 0 3 3) (bcdef 1 3 3 2)
             (bcdef 1 1 3 0) (bacea 2 3 3 0) (bacfa 4 3 1 1) z)
    (choose6 (abbcc 1 4 2 3) (abccb 1 0 4 2) (bacfa 2 0 2 2)
             (bacfa 3 0 4 3) (bacea 2 0 2 2) (aaabc 1 3 2 2) z)
    y

private def entry (x y z : Fin 6) : Witness :=
  choose6 line0 line1 line2 line3 line4 line5 x y z

private def good (x y z : Fin 6) : Prop :=
  let a := entry x y z
  let g := sample (source a.sourceId) a.scale a.shift a.slope a.start
  a.scale ≠ 0 ∧ a.slope ≠ 0 ∧ ∀ k s, triple (x,y,z) k s * (g k 1 - g k 0) = g k s - g k 0

private instance (x y z : Fin 6) : Decidable (good x y z) := by unfold good; infer_instance

private theorem verified₀ : ∀ y z : Fin 6, good 0 y z := by decide

private theorem verified₁ : ∀ y z : Fin 6, good 1 y z := by decide
private theorem verified₂ : ∀ y z : Fin 6, good 2 y z := by decide
private theorem verified₃ : ∀ y z : Fin 6, good 3 y z := by decide
private theorem verified₄ : ∀ y z : Fin 6, good 4 y z := by decide
private theorem verified₅ : ∀ y z : Fin 6, good 5 y z := by decide

private theorem match_entry (x y z : Fin 6) :
    Related (source (entry x y z).sourceId) (triple (x,y,z)) := by
  have six : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
  have ok : good x y z := by
    rcases six x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact verified₀ y z
    · exact verified₁ y z
    · exact verified₂ y z
    · exact verified₃ y z
    · exact verified₄ y z
    · exact verified₅ y z
  let a := entry x y z
  let g := source a.sourceId
  let σ := (fibre (unitAt a.slope ok.2.1) a.start).trans (g a.shift).symm
  apply pack g _ σ (unitAt a.scale ok.1) a.shift
  intro k
  exact fit (triple (x,y,z) k) (σ.trans (g (a.scale*k+a.shift))) (ok.2.2 k)

private def result : Option Test → ℕ
  | none => 113
  | some r => Orbit.modelCount r

private theorem source_defect (r : Option Test) : Quintic.R (source r) 1 = result r := by
  cases r with
  | none =>
    have h := power_moments.2.1
    rw [literal] at h
    exact_mod_cast h
  | some t => exact (Orbit.checked t).1

/-- Cyclic orbit count of the chart for a shape. -/
def value (p : Shape) : ℕ :=
  result (entry (tail p).1 (tail p).2.1 (tail p).2.2).sourceId

/-- The table entry computes the real defect of each translated shape. -/
theorem evaluated (n : Z) (p : Shape) : Quintic.R (patterns (.inr (n,p))).val 1 = value p := by
  obtain ⟨x,y,z,e⟩ : ∃ x y z, tail p = (x,y,z) := ⟨_,_,_,rfl⟩
  rw [(Orbit.preserved (shape n p)).1, e, (Orbit.preserved (match_entry x y z)).1,
    source_defect, value, e]

/-- Multiplicities before translating the five nonidentity choices. -/
@[expose] def tally (r : ℕ) : ℕ := ∑ p : Shape, if value p = r then 1 else 0

private theorem nested (r : ℕ) :
    tally r =
      (∑ x : Fin 6, ∑ y : Fin 6, ∑ z : Fin 6,
        if value (.inl (x,y,z)) = r then 1 else 0) +
      ((∑ x : Fin 6, ∑ y : Fin 6, if value (.inr (.inl (x,y))) = r then 1 else 0) +
      ((∑ x : Fin 6, if value (.inr (.inr (.inl x))) = r then 1 else 0) +
        if value (.inr (.inr (.inr ()))) = r then 1 else 0)) := by
  unfold tally
  simp only [Shape, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique]

/-- All 259 nonconstant shapes have been counted exactly once. -/
theorem totals : tally 77 = 80 ∧ tally 81 = 124 ∧ tally 85 = 40 ∧ tally 89 = 10 ∧
    tally 113 = 5 ∧ tally 145 = 0 := by
  simp only [nested]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

end

end Butson.Fifth.Arrangement
