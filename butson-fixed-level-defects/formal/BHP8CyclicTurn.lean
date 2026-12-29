module

public import BHP8Cartesian
public import BHP8CyclicCoordinate
public import BHP8PeakBlocks
public import BHP8EulerPlane
public import Mathlib.Topology.Instances.Matrix

public section

/- The turn of the integration receiver is the same positive,
   right-column E-motion, not its transpose. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Cyclic
open Butson.EightMoment.Rotation.Circles

theorem turn_op (z : ℂ) : Cartesian.op (turn z) = E z.re z.im := by
  funext x
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Cartesian.op,Cartesian.atRow,turn,E,
      show (1 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide,show (2 : Fin 3) ≠ 1 by decide]; ring

/-- Embed a circle element as a proper rotation fixing the first coordinate axis. -/
@[expose] def spin (z : Circle) : Cartesian.SO3 := ⟨turn z,by
  have hz : (z : ℂ).re^2 + (z : ℂ).im^2 = 1 := on_circle z
  obtain ⟨M,m⟩ := Cartesian.realize (properE hz)
  have e : turn z = M.val := by
    apply Matrix.ext
    intro i k
    rw [← Cartesian.probe (turn z) i k,← Cartesian.probe M.val i k,turn_op]
    exact congrArg (fun y => Cartesian.coord y i)
      (congrFun m (Cartesian.axis k)).symm
  rw [e]
  exact M.property⟩

theorem spin_read (z : Circle) :
    Cartesian.toCartesian (spin z) = E (xy z).1 (xy z).2 := turn_op z

theorem spin_one : spin 1 = 1 := by
  apply Cartesian.injective
  rw [spin_read,xy_one,Cartesian.toCartesian_one]
  funext x
  simp [E]

theorem spin_mul (z w : Circle) : spin (z*w) = spin z * spin w := by
  apply Cartesian.injective
  rw [Cartesian.toCartesian_mul,spin_read,spin_read,spin_read,xy_mul]
  funext x
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
    simp only [E,Turn.times,Function.comp_apply] <;> ring

theorem spin_cont : Continuous spin := by
  have p : Continuous (fun z : Circle => turn (z : ℂ)) := by
    apply continuous_matrix
    intro i j
    have r : Continuous (fun z : Circle => (z : ℂ).re) := continuous_fst.comp continuous_xy
    have m : Continuous (fun z : Circle => (z : ℂ).im) := continuous_snd.comp continuous_xy
    by_cases a : i=0
    · simp only [turn,Matrix.of_apply,ite_eq_left a]
      exact continuous_const
    by_cases b : j=0
    · simp only [turn,Matrix.of_apply,ite_eq_right a,ite_eq_left b]
      exact continuous_const
    by_cases c : i=j
    · simp only [turn,Matrix.of_apply,ite_eq_right a,ite_eq_right b,ite_eq_left c]
      exact r
    by_cases d : i=1
    · simp only [turn,Matrix.of_apply,ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_left d]
      exact m.neg
    · simp only [turn,Matrix.of_apply,ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right d]
      exact m
  exact p.subtype_mk (fun z => (spin z).property)

end Butson.EightMoment.PeakBridge.Cyclic
