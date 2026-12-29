module

public import RFT41OrdinaryNatural

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

variable (h : Raising.{u})

theorem before_zero (x : cq X 0) : before h X 0 x = x := by
  rw [before, LinearMap.id_apply]

theorem before_succ (n : ℕ) (x : cq X (n + 1)) :
    before h X (n + 1) x = x + grow n (h n) X (bd X n x) := by
  rw [before, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply]

theorem refine_read (n : ℕ) (x : cq X n) :
    refineOp h X n x = before h X n x + bd X n (grow n (h n) X x) := rfl

theorem before_bd (n : ℕ) (x : cq X (n + 1)) :
    before h X n (bd X n x) = bd X n x := by
  cases n with
  | zero => exact before_zero h _
  | succ m => rw [before_succ, bd_bd, map_zero, add_zero]

theorem bd_before (n : ℕ) (x : cq X (n + 1)) :
    bd X n (before h X (n + 1) x) = refineOp h X n (bd X n x) := by
  rw [before_succ, map_add, refine_read, before_bd]

theorem before_act (n : ℕ) (f : X ⟶ Y) (x : cq X n) :
    before h Y n (act f n x) = act f n (before h X n x) := by
  cases n with
  | zero => rw [before_zero, before_zero]
  | succ m => rw [before_succ, before_succ, map_add, bd_act, grow_act]

theorem refine_act (n : ℕ) (f : X ⟶ Y) (x : cq X n) :
    refineOp h Y n (act f n x) = act f n (refineOp h X n x) := by
  rw [refine_read, refine_read, before_act, grow_act, map_add, bd_act]

theorem refine_atom (n : ℕ) (x : simplexQ.{u} n ⟶ X) :
    refineOp h X n (atom n x) = act x n (refineOp h (simplexQ n) n (basic n)) := by
  rw [← refine_act, basic_act]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
