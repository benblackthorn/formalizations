module

public import RFT41OrdinaryStations
import Mathlib.Tactic.Abel

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

variable (d k : ℕ)

theorem run_begin (n : ℕ) (x : cq (simplexQ.{u} d) n) :
    runPrism d k n 0 x = 0 := by
  rw [runPrism, LinearMap.zero_apply]

theorem run_step (n j : ℕ) (x : cq (simplexQ.{u} d) n) :
    runPrism d k n (j + 1) x = runPrism d k n j x + sweep (strip d k j) n x := by
  rw [runPrism, LinearMap.add_apply]

theorem telescope_zero (j : ℕ) (x : cq (simplexQ.{u} d) 0) :
    bd (simplexQ d) 0 (runPrism d k 0 j x) = act (station d k j) 0 x - x := by
  induction j with
  | zero => rw [run_begin, map_zero, station_first, act_id, sub_self]
  | succ j ih =>
    rw [run_step, map_add, ih, sweep_zero, strip_start, strip_finish]
    abel

theorem telescope_succ (n j : ℕ) (x : cq (simplexQ.{u} d) (n + 1)) :
    bd (simplexQ d) (n + 1) (runPrism d k (n + 1) j x) +
      runPrism d k n j (bd (simplexQ d) n x) =
    act (station d k j) (n + 1) x - x := by
  induction j with
  | zero => rw [run_begin, run_begin, map_zero, zero_add, station_first, act_id, sub_self]
  | succ j ih =>
    have hs := sweep_succ (strip d k j) n x
    rw [strip_start, strip_finish] at hs
    rw [run_step, run_step, map_add, add_add_add_comm, ih, hs]
    abel

theorem total_zero (x : cq (simplexQ.{u} d) 0) :
    x + bd (simplexQ d) 0 (completeQ d k 0 x) = act (station d k (k + 1)) 0 x := by
  rw [completeQ, telescope_zero]
  abel

theorem total_succ (n : ℕ) (x : cq (simplexQ.{u} d) (n + 1)) :
    x + bd (simplexQ d) (n + 1) (completeQ d k (n + 1) x) =
      act (station d k (k + 1)) (n + 1) x - completeQ d k n (bd (simplexQ d) n x) := by
  have h := telescope_succ d k n (k + 1) x
  simp only [completeQ]
  rw [eq_sub_iff_add_eq.mpr h]
  abel

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
