module

public import BHSecantOrbitBase

import BHC5PartialFourier

/-! Synthesis with the Fourier atoms of the block construction. On each
fixed pair of sites the map is the product of two positive transforms,
scaled by the reciprocal of the prime. -/

public section

namespace Butson.Secant.Orbit

open FourierLetter SheetMeasure.Partial DirectionLaw DirectionLaw.Modes

noncomputable section

variable {p : ℕ} [Fact p.Prime]

private theorem transform_injective :
    Function.Injective (transform (positive p) (1 : ZMod p)) := by
  intro f g h
  funext i
  have e (v : ZMod p → ℂ) := undo (positive_primitive p) (-1) (by simp) v i
  simp only [neg_neg] at e
  have ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  apply mul_left_cancel₀ ne
  rw [← e, ← e, h]

/-- Each column is the physical atom with the indicated sites and frequencies. -/
def synthesis (p : ℕ) : Matrix (Cell p) (State p) ℂ :=
  Matrix.of fun z s => atom (positive p) s.1 s.2.1 s.2.2.1 s.2.2.2 z

private theorem synthesis_at (f : State p → ℂ) (t a x l : ZMod p) :
    (synthesis p).mulVec f ((t, a), (x, l)) =
      (p : ℂ)⁻¹ * transform (positive p) 1
        (fun h => transform (positive p) 1 (fun d => f (t, l, h, d)) x) a := by
  change (∑ s : State p, synthesis p ((t, a), (x, l)) s * f s) = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    · rw [Fintype.sum_prod_type]
      simp only [synthesis, Matrix.of_apply, atom, ite_true, transform, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun d _ => ?_
      rw [tone_add (positive_primitive p), mul_comm h a, mul_comm d x]
      simp only [mul_assoc]
    · intro l' _ h
      simp [synthesis, atom, Ne.symm h]
  · intro t' _ h
    simp [synthesis, atom, Ne.symm h]

private theorem synthesis_injective :
    Function.Injective ((synthesis p).mulVecLin) := by
  intro f g h
  have pair (t l x : ZMod p) :
      (fun u => transform (positive p) 1 (fun d => f (t, l, u, d)) x) =
      (fun u => transform (positive p) 1 (fun d => g (t, l, u, d)) x) := by
    apply transform_injective
    funext a
    have e := congrFun h ((t, a), (x, l))
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, synthesis_at, synthesis_at] at e
    exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne p))) e
  funext s
  obtain ⟨t, l, u, d⟩ := s
  have inner : (fun y => f (t, l, u, y)) = (fun y => g (t, l, u, y)) :=
    transform_injective (funext fun x => congrFun (pair t l x) u)
  exact congrFun inner d

/-- A single Fourier basis realizes all twists of every block family. -/
def frame (p : ℕ) [Fact p.Prime] : (State p → ℂ) ≃ₗ[ℂ] (Cell p → ℂ) :=
  LinearEquiv.ofInjectiveOfFinrankEq ((synthesis p).mulVecLin) synthesis_injective (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    simp [State, Cell, Axis, SheetMeasure.Partial.Sites, Fintype.card_prod, mul_assoc])

/-- Synthesis is the forward map of the Fourier equivalence. -/
theorem frame_apply (f : State p → ℂ) : frame p f = (synthesis p).mulVec f := by
  change (frame p).toLinearMap f = _
  rw [frame, LinearEquiv.coe_ofInjectiveOfFinrankEq, Matrix.mulVecLin_apply]

/-- The twisted rectangle sends each synthesis column forward by one step. -/
theorem synthesis_step (F : Family p) (u : (ZMod p)ˣ) (z : Cell p) (s : State p) :
    (SheetMeasure.rectangle (SheetMeasure.Cyclo.twist (seed (positive p) F) u) *
      synthesis p) z s = synthesis p z (step F u s) := by
  obtain ⟨t, l, h, d⟩ := s
  exact congrFun (on_atom (positive_primitive p) F u t l h d) z

end

end Butson.Secant.Orbit
