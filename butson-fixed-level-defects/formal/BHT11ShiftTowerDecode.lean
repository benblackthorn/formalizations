module

public import BHT11ShiftTowerPack
public import BHT11ShiftTowerAtom
public import BHC5RowFixed

import BHT11ShiftLevel
import BHT11ShiftPair
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace Butson.ShiftChart.Tower

variable {ℓ : ℕ} [Fact ℓ.Prime]
open Butson.PrimeClock Butson.FourierLetter
open BHP3Rect Butson.SheetMeasure

variable {r : ℕ} {ξ : ℂ}

/-- Apply the corresponding twisted operator to each frequency amplitude separately. -/
def act (ξ : ℂ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (u : (ZMod ℓ)ˣ)
    (X : ShelfAt ℓ r) : ShelfAt ℓ r := fun w => imageMode ξ π D u w (X w)

theorem action (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (u : (ZMod ℓ)ˣ) (X : ShelfAt ℓ r) :
    (rectangle (Cyclo.twist (actual ξ π D r) u)).mulVec
      (Physical.vector (build ξ X)) =
      Physical.vector (build ξ (act ξ π D u X)) := by
  funext y
  change (∑ p, rectangle (Cyclo.twist (actual ξ π D r) u) y p *
    (∑ w, atom ξ w (X w) p)) =
      ∑ w, atom ξ w (imageMode ξ π D u w (X w)) y
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun w _ => atom_action hz π D u w (X w) y)

private theorem unphase (hz : IsPrimitiveRoot ξ ℓ) (e : ZMod ℓ) (v w : ℂ) :
    tone ξ (-e) * v = w ↔ v = tone ξ e * w := by
  constructor
  · intro h
    rw [← h, ← mul_assoc, ← tone_add hz, add_neg_cancel]
    simp [tone]
  · intro h
    rw [h, ← mul_assoc, ← tone_add hz, neg_add_cancel]
    simp [tone]

theorem build_rows_iff (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (u : (ZMod ℓ)ˣ) (X : ShelfAt ℓ r) :
    build ξ X ∈ Numbered.rows (RingHom.id ℂ) (Cyclo.twist (actual ξ π D r) u) ↔
    ∀ (w : KeyAt ℓ r) (s k x : ZMod ℓ), flow ξ π D u w.2.2 (X w) s k x =
      tone ξ (FifthCount.label w.1 w.2.1 * u.inv) * X w s k x := by
  have hb := paired_twist_balanced (H := seed ξ π D) hz u (twist_balanced hz π D u) r
  rw [Physical.row_fixed hb, action hz]
  constructor
  · intro e
    have he : act ξ π D u X = X := by
      apply (book hz r).injective
      apply Matrix.ext
      intro i j
      exact congrFun e (i,j)
    intro w s k x
    apply (unphase hz _ _ _).mp
    exact congrFun (congrFun (congrFun (congrFun he w) s) k) x
  · intro e
    have he : act ξ π D u X = X := by
      funext w s k x
      exact (unphase hz _ _ _).mpr (e w s k x)
    rw [he]

/-- Restriction to one subspace works for an arbitrary set of units.
    The inverse coefficient change is independent of that set. -/
theorem book_iff (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (S : Set (ZMod ℓ)ˣ) (Y : TableAt ℓ r) :
    (∀ u ∈ S, Y ∈ Numbered.rows (RingHom.id ℂ) (Cyclo.twist (actual ξ π D r) u)) ↔
    ∀ w : KeyAt ℓ r, (book hz r).symm Y w ∈
      sector ξ π D S w.2.2 (FifthCount.label w.1 w.2.1) := by
  have step (u : (ZMod ℓ)ˣ) :
      Y ∈ Numbered.rows (RingHom.id ℂ) (Cyclo.twist (actual ξ π D r) u) ↔
      ∀ (w : KeyAt ℓ r) (s k x : ZMod ℓ), flow ξ π D u w.2.2 ((book hz r).symm Y w) s k x =
        tone ξ (FifthCount.label w.1 w.2.1 * u.inv) * (book hz r).symm Y w s k x := by
    have hh : build ξ ((book hz r).symm Y) = Y := (book hz r).apply_symm_apply Y
    have e := build_rows_iff hz π D u ((book hz r).symm Y)
    rw [hh] at e
    exact e
  constructor
  · intro e w
    apply (mem_sector ξ π D S w.2.2 (FifthCount.label w.1 w.2.1) _).mpr
    exact fun u hu => (step u).mp (e u hu) w
  · intro e u hu
    apply (step u).mpr
    intro w
    exact (mem_sector ξ π D S w.2.2 (FifthCount.label w.1 w.2.1) _).mp (e w) u hu

end Butson.ShiftChart.Tower
end
