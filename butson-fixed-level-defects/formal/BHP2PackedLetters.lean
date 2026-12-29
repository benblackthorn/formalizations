module

public import BHT1LiteralGroup
public import Mathlib.LinearAlgebra.Matrix.Reindex

import BHP2FiniteShadow

public section

noncomputable section
namespace BHP2Finite.Series
open Butson.TensorScale
open Butson.SheetMeasure
open Butson.SheetMeasure.Physical (Balanced)
open Butson.SheetMeasure.Moments (tensor)

/-- Row or column words for tensor powers of a conjugate pair. -/
abbrev Power (I : Type) (r : ℕ) := Fin r → I × I

/-- Pair first, then use one matrix in every tensor slot. The ring reindexing
    is by the inverse equivalence so evaluation uses zip in the forward direction. -/
def packed (I : Type) [Fintype I] [DecidableEq I] (r : ℕ) :
    Literal.Ambient I →* Matrix (Power I r × Power I r) (Power I r × Power I r) ℂ where
  toFun g := Matrix.reindexRingEquiv ℂ (Literal.zip (Literal.regroup I) r).symm
    (tensor r (pairAction (Literal.forget I) g))
  map_one' := by rw [map_one, map_one, map_one]
  map_mul' := by
    intro g h
    rw [map_mul, map_mul, map_mul]

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {m : ℕ} [NeZero m] {ζ : ℂ} (A : Matrix I I ℂ)
  (hz : IsPrimitiveRoot ζ m) (ht : ∀ i j, A i j ^ m = 1) (hb : Balanced A)
  (r : ℕ) (tx : ∀ i j, tensor r (Literal.pair A) i j ^ m = 1)
  (bx : Balanced (tensor r (Literal.pair A)))

theorem packed_letter (w : (ZMod m)ˣ) :
    Literal.forget (Power I r) (Literal.letter (tensor r (Literal.pair A)) hz tx bx w) =
      packed I r (Literal.letter A hz ht hb w) := by
  have factors := Literal.lift_pair (H := A) (A := Literal.forget I)
    (b := Literal.letter A hz ht hb) (fun _ => rfl) w
  apply Matrix.ext
  intro i j
  have entry := Literal.tensor_rectangle (Cyclo.twist (Literal.pair A) w) r i j
  rw [← Literal.twist_tower] at entry
  refine entry.trans ?_
  change _ =
    ∏ t : Fin r, pairAction (Literal.forget I) (Literal.letter A hz ht hb w)
      (Literal.regroup I (i.1 t, i.2 t)) (Literal.regroup I (j.1 t, j.2 t))
  exact Finset.prod_congr rfl (fun t _ =>
    factors (i.1 t, i.2 t) (j.1 t, j.2 t))

theorem at_power (finite : Finite ↥(Literal.joint A hz ht hb)) :
    Finite ↥(Literal.joint (tensor r (Literal.pair A)) hz tx bx) ∧
    Finite ↥(Literal.cyclic (tensor r (Literal.pair A)) hz tx bx) := by
  let : Finite ↥(Literal.joint A hz ht hb) := finite
  let model := (packed I r).comp (Literal.joint A hz ht hb).subtype
  have hj : Finite ↥(Literal.joint (tensor r (Literal.pair A)) hz tx bx) := by
    refine finite_shadow (Literal.forget (Power I r)) (fun _ _ h => Subtype.ext h)
      model (Literal.letter (tensor r (Literal.pair A)) hz tx bx) ?_
    intro w
    refine ⟨Literal.liftLetter A hz ht hb w, ?_⟩
    change _ = packed I r (Literal.liftLetter A hz ht hb w).val
    rw [Literal.liftLetter_for_readback]
    exact packed_letter A hz ht hb r tx bx w
  let : Finite ↥(Literal.joint (tensor r (Literal.pair A)) hz tx bx) := hj
  exact ⟨hj, inferInstance⟩

end BHP2Finite.Series
