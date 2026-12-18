module

public import ConductorDescent.Statements.FreeCoordinates
import ConductorDescent.Support.FreeBasis
import ConductorDescent.Support.RecoverPhases
import ConductorDescent.Support.RotateCycles

/-!
# A torus of normalized pairs for a fixed choice of cycles
-/

public section

namespace ConductorDescent

universe u

open Slot

theorem free_parameters :
  ∀ (k r h : ℕ) [NeZero h] (G : Type u) [Group G] [Fintype G],
    1 < k → Odd k → r.Prime → r ∣ k → 1 < Fintype.card G → Fintype.card G + 1 = h * r →
    ∀ (P : OrderedRows G) (C : Book G h) (L : LagBook G h),
      Recorded k r P C → RecordedLags r P L →
      (∃ (s : ℕ) (X : Fin s → Values h ℤ), FreeBasis C L X) ∧
      ∀ (s : ℕ) (X : Fin s → Values h ℤ), FreeBasis C L X →
        let U := {z : Fin s → ℂ | ∀ j, ‖z j‖ = 1}
        let Y := vary C P X
        Y (fun _ => 1) = P ∧ Set.InjOn Y U ∧ (∀ z ∈ U, UnitSolution (Y z)) ∧
        ∀ z ∈ U, ∀ t : G, t ≠ 1 → ∀ j : Fin (2 * h), ∃ w : ℂ, ‖w‖ = 1 ∧
          ∀ i, L t i = j →
            correctedList (Y z).1 (Y z).2 t i = w * correctedList P.1 P.2 t i := by
  intro k r h _ G _ _ hk _ hr _ _ _ P C L R T
  refine ⟨free_basis C L, fun s X B => ?_⟩
  exact ⟨by simp [vary, monomialPair], unique_phases (by omega) R B,
    fun _ u => varied_solution (by omega) hr.one_lt R T B u,
    fun _ u => rotated T B u⟩

theorem free_parameters_statement : FreeParameters.{u} := free_parameters

end ConductorDescent
