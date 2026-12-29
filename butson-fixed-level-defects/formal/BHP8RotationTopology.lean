module

public import BHP8Cartesian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Topology.Order
public import Mathlib.Topology.Constructions

public section

/- All the operations are for the actual real special orthogonal group
   in the entry topology.  No new global instances. -/
noncomputable section
namespace BHP8Eighth.Canonical
open Butson.EightMoment.Rotation.Circles.Cartesian

theorem inverse_val (M : SO3) : (M⁻¹).val = M.val.transpose := by
  have m := Matrix.mem_specialOrthogonalGroup_iff.mp M.property
  have h : M.val * M.val.transpose = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp m.1
  have k : (M⁻¹).val * M.val = 1 :=
    congrArg (fun N : SO3 => N.val) (inv_mul_cancel M)
  calc
    _ = (M⁻¹).val * (M.val * M.val.transpose) := by rw [h,mul_one]
    _ = M.val.transpose := by rw [← mul_assoc,k,one_mul]

theorem rotation_group : IsTopologicalGroup SO3 where
  continuous_mul := by
    have v : Continuous (fun M : SO3 => M.val) := continuous_subtypeVal
    have c : Continuous (fun p : SO3 × SO3 => p.1.val * p.2.val) :=
      (v.comp continuous_fst).matrix_mul (v.comp continuous_snd)
    exact c.subtype_mk (fun p => (p.1*p.2).property)
  continuous_inv := by
    have v : Continuous (fun M : SO3 => M.val) := continuous_subtypeVal
    have c : Continuous (fun M : SO3 => (M⁻¹).val) := by
      simp only [inverse_val]
      exact v.matrix_transpose
    exact c.subtype_mk (fun M => (M⁻¹).property)

theorem rotation_countable : FirstCountableTopology SO3 := by
  let : FirstCountableTopology Board := by
    change FirstCountableTopology (Fin 3 → Fin 3 → ℝ)
    infer_instance
  exact TopologicalSpace.firstCountableTopology_induced SO3 Board Subtype.val

theorem tick_group (q : ℕ) [NeZero q] : IsTopologicalGroup (Multiplicative (Fin q)) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

end BHP8Eighth.Canonical
