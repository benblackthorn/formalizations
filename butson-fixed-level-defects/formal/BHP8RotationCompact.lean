module

public import BHP8RotationTopology

import BHP8CyclicTurn
import BHP8EulerGenerate
import Mathlib.Topology.Compactness.Compact

public section

/- E-F-E compactness for the very matrix group used for the integral.
   Surjection is sufficient: no angular probability is pushed along it. -/
noncomputable section
namespace BHP8Eighth.Canonical
open Butson.EightMoment.Rotation.Circles
open Butson.EightMoment.Rotation.Circles.Cartesian
open Butson.EightMoment.PeakBridge.Cyclic

/-- Positive quarter-turn about the third Cartesian axis. -/
private def swivel (x : Point) : Point := (-x.2.1,x.1,x.2.2)
/-- Negative quarter-turn about the third Cartesian axis. -/
private def unwind (x : Point) : Point := (x.2.1,-x.1,x.2.2)

private theorem swivel_proper : ProperMove swivel := by
  constructor
  · intro x y; simp only [dot,swivel]; ring
  · intro x y z; simp only [volume,swivel]; ring

private theorem unwind_proper : ProperMove unwind := by
  constructor
  · intro x y; simp only [dot,unwind]; ring
  · intro x y z; simp only [volume,unwind]; ring

private theorem middle (a b : ℝ) : swivel ∘ (E a b ∘ unwind) = F a b := by
  funext x
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;>
    simp only [swivel,E,unwind,F,Function.comp_apply] <;> ring

/-- Unit circle point with the prescribed cosine and sine coordinates. -/
private def lamp (a b : ℝ) (h : a^2+b^2=1) : Circle := ⟨⟨a,b⟩,by
  let z : ℂ := ⟨a,b⟩
  change z ∈ Metric.sphere (0 : ℂ) 1
  rw [Metric.mem_sphere,dist_zero_right]
  have k : Complex.normSq z = 1 := (energy z).symm.trans h
  rw [Complex.normSq_eq_norm_sq] at k
  nlinarith only [k,norm_nonneg z]⟩

private theorem read_lamp (a b : ℝ) (h : a^2+b^2=1) :
    toCartesian (spin (lamp a b h)) = E a b := spin_read _

theorem rotation_compact : CompactSpace SO3 := by
  let := rotation_group
  obtain ⟨P,hp⟩ := realize swivel_proper
  obtain ⟨Q,hq⟩ := realize unwind_proper
  let sweep (x : Circle × Circle × Circle) :=
    spin x.1 * ((P * (spin x.2.1 * Q)) * spin x.2.2)
  have t : Continuous (fun x : Circle × Circle × Circle => spin x.1) :=
    spin_cont.comp continuous_fst
  have m : Continuous (fun x : Circle × Circle × Circle => spin x.2.1) :=
    spin_cont.comp (continuous_fst.comp continuous_snd)
  have n : Continuous (fun x : Circle × Circle × Circle => spin x.2.2) :=
    spin_cont.comp (continuous_snd.comp continuous_snd)
  have l : Continuous (fun _ : Circle × Circle × Circle => P) := continuous_const
  have r : Continuous (fun _ : Circle × Circle × Circle => Q) := continuous_const
  have cs : Continuous sweep := t.mul ((l.mul (m.mul r)).mul n)
  have onto : Function.Surjective sweep := by
    intro M
    obtain ⟨a,b,c,d,u,v,h,k,p,w⟩ := euler (proper M)
    refine ⟨(lamp a b h,lamp c d k,lamp u v p),Cartesian.injective ?_⟩
    simp only [sweep,toCartesian_mul,hp,hq,read_lamp,middle,w]
  exact Function.Surjective.compactSpace cs onto

end BHP8Eighth.Canonical
