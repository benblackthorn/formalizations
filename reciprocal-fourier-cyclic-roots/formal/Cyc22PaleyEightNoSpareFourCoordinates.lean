module

public import Cyc22PaleyEightNoSpareNoFive

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FourCut

/-- A row origin and ordered nonzero scale; a column origin. The
column radius is not part of the normalization. -/
structure Chart where
  /-- Translation of row coordinates in the four-cut chart. -/
  m : F
  /-- Nonzero scale applied to rows and inverted on columns. -/
  a : F
  unit : a ≠ 0
  /-- Translation of column coordinates in the four-cut chart. -/
  u : F

/-- Affine permutation on rows with the given center and scale. -/
@[expose] def Chart.row (k : Chart) : F ≃ F where
  toFun x := k.m+k.a*x
  invFun l := (l-k.m)/k.a
  left_inv x := by
    dsimp only
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ k.unit]
  right_inv l := by
    dsimp only
    rw [mul_div_cancel₀ _ k.unit]; ring

/-- Affine permutation on columns with the reciprocal scale. -/
@[expose] def Chart.col (k : Chart) : F ≃ F where
  toFun v := k.u+v/k.a
  invFun l := k.a*(l-k.u)
  left_inv v := by dsimp only; rw [add_sub_cancel_left,mul_div_cancel₀ _ k.unit]
  right_inv l := by dsimp only; rw [mul_div_cancel_left₀ _ k.unit]; ring

theorem Chart.row_at (k : Chart) (x : F) : k.row x = k.m+k.a*x := rfl
theorem Chart.col_at (k : Chart) (x : F) : k.col x = k.u+x/k.a := rfl
theorem Chart.col_back (k : Chart) (x : F) : k.col.symm x = k.a*(x-k.u) := rfl

/-- Read the same labels in the new coordinates. -/
abbrev pullKeys (e : F ≃ F) (X : Keys) := X.image e.symm
/-- Image of a key set under a residue equivalence. -/
abbrev sendKeys (e : F ≃ F) (X : Keys) := X.image e

theorem pull_mem (e : F ≃ F) (X : Keys) (x : F) :
    x ∈ pullKeys e X ↔ e x ∈ X := by
  rw [pullKeys,Finset.mem_image]
  constructor
  · rintro ⟨y,h,rfl⟩
    simpa using h
  exact fun h => ⟨_,h,e.symm_apply_apply x⟩

theorem send_mem (e : F ≃ F) (X : Keys) (x : F) :
    x ∈ sendKeys e X ↔ e.symm x ∈ X := pull_mem e.symm X x

theorem send_pull (e : F ≃ F) (X : Keys) : sendKeys e (pullKeys e X) = X := by
  ext x
  rw [send_mem,pull_mem,e.apply_symm_apply]

theorem pull_send (e : F ≃ F) (X : Keys) : pullKeys e (sendKeys e X) = X :=
  send_pull e.symm X

theorem pull_card (e : F ≃ F) (X : Keys) : (pullKeys e X).card = X.card :=
  Finset.card_image_of_injective _ e.symm.injective

theorem pull_compl (e : F ≃ F) (X : Keys) : (pullKeys e X)ᶜ = pullKeys e Xᶜ := by
  ext x
  rw [Finset.mem_compl,pull_mem,pull_mem,Finset.mem_compl]

theorem pull_missing (e : F ≃ F) (X Y : Keys) :
    (pullKeys e X ∪ pullKeys e Y)ᶜ = pullKeys e (X ∪ Y)ᶜ := by
  ext x
  simp only [Finset.mem_compl,Finset.mem_union,pull_mem]

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
