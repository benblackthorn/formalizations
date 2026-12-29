module

public import BHT11ShiftTowerDot
public import BHT11ShiftTowerPack
public import BHT11ShiftTowerAtom
public import BHT11ShiftFlow
public import BHT11FifthTotals
public import BHT11ClockDetect
public import BHP3OrderedCells
public import BHC5RationalRows
public import Mathlib.LinearAlgebra.Dimension.Constructions

import BHT11ShiftTowerDecode
import BHT11ClockLetters
import BHC5RealRows
import Mathlib.Data.Fintype.BigOperators

public section

noncomputable section
namespace Butson.ShiftChart.Tower

variable {ℓ : ℕ} [Fact ℓ.Prime]
open Butson.PrimeClock
open BHP3Rect Butson.SheetMeasure

variable {r : ℕ} {ξ : ℂ}

/-- Restrict Fourier synthesis to a solution space characterized mode by mode. -/
def restrict (hz : IsPrimitiveRoot ξ ℓ) (L : Submodule ℂ (TableAt ℓ r))
    (M : KeyAt ℓ r → Submodule ℂ (VAt ℓ))
    (bind : ∀ Y, Y ∈ L ↔ ∀ w, (book hz r).symm Y w ∈ M w) :
    L ≃ₗ[ℂ] ((w : KeyAt ℓ r) → M w) := by
  let E := (book hz r).symm
  have both (Y : TableAt ℓ r) : Y ∈ L ↔ ∀ w, E Y w ∈ M w := bind Y
  have back (f : (w : KeyAt ℓ r) → M w) :
      E.symm (fun w => (f w).val) ∈ L := by
    apply (both _).mpr
    rw [E.apply_symm_apply]
    exact fun w => (f w).property
  exact
    { toFun := fun x w => ⟨E x.val w, (both _).mp x.property w⟩
      invFun := fun f => ⟨E.symm (fun w => (f w).val), back f⟩
      left_inv := by
        intro x
        apply Subtype.ext
        exact E.symm_apply_apply x.val
      right_inv := by
        intro f
        funext w
        apply Subtype.ext
        exact congrFun (E.apply_symm_apply (fun j => (f j).val)) w
      map_add' := by
        intro x y
        funext w
        apply Subtype.ext
        exact congrFun (map_add E x.val y.val) w
      map_smul' := by
        intro c x
        funext w
        apply Subtype.ext
        exact congrFun (map_smul E c x.val) w }

theorem total_of_rows (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (S : Set (ZMod ℓ)ˣ) (L : Submodule ℂ (TableAt ℓ r))
    (bind : ∀ X, X ∈ L ↔ ∀ u ∈ S,
      X ∈ Numbered.rows (RingHom.id ℂ) (Cyclo.twist (actual ξ π D r) u)) :
    Module.finrank ℂ L = FifthCount.total r (fun τ =>
      ∑ h : ZMod ℓ, Module.finrank ℂ (sector ξ π D S h τ)) := by
  let M := fun w : KeyAt ℓ r => sector ξ π D S w.2.2 (FifthCount.label w.1 w.2.1)
  have e := restrict hz L M (fun X => (bind X).trans (book_iff hz π D S X))
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Fintype.sum_prod_type]
  unfold FifthCount.total
  refine Finset.sum_congr rfl ?_
  intro α _
  rw [Fintype.sum_prod_type]

private theorem twist_one (A : TableAt ℓ r) : Cyclo.twist A (1 : (ZMod ℓ)ˣ) = A := by
  apply Matrix.ext
  intro i j
  change A i j ^ (1 : ZMod ℓ).val = _
  rw [ZMod.val_one, pow_one]

theorem real_total (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (r : ℕ) :
    Module.finrank ℝ (Numbered.rows Complex.ofRealHom
      (paired (p := ℓ) (r := r) (seed ξ π D) ξ)) =
    FifthCount.total r (fun τ =>
      ∑ h : ZMod ℓ, Module.finrank ℂ (sector ξ π D ({1} : Set (ZMod ℓ)ˣ) h τ)) := by
  rw [Cyclo.real_dimension]
  refine total_of_rows (r := r) hz π D {1} _ ?_
  intro X
  constructor
  · intro e u hu
    rw [Set.mem_singleton_iff.mp hu, twist_one]
    exact e
  · intro e
    have h := e 1 (Set.mem_singleton 1)
    rw [twist_one] at h
    exact h

theorem rational_total (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (r : ℕ) :
    Module.finrank ℚ (Numbered.rows (Rat.castHom ℂ)
      (paired (p := ℓ) (r := r) (seed ξ π D) ξ)) =
    FifthCount.total r (fun τ =>
      ∑ h : ZMod ℓ, Module.finrank ℂ (sector ξ π D (Set.univ : Set (ZMod ℓ)ˣ) h τ)) := by
  have hh := paired_root (r := r) hz (dvd_refl ℓ) (seed ξ π D) (entries hz π D)
  rw [Cyclo.rational_dimension hz _ hh]
  refine total_of_rows (r := r) hz π D Set.univ _ ?_
  intro X
  change (∀ u : (ZMod ℓ)ˣ, X ∈ Numbered.rows (RingHom.id ℂ)
    (Cyclo.twist (actual ξ π D r) u)) ↔ _
  exact ⟨fun h u _ => h u, fun h u => h u (Set.mem_univ u)⟩

end Butson.ShiftChart.Tower
end
