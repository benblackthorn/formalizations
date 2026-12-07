-- Documentation revised and an empty section removed for the Hadamard counting supplement.
/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.Transport

@[expose] public section

open Module Real Submission.Voronoi
open scoped Real InnerProductSpace RealInnerProductSpace Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# Voronoi cells under surjective linear isometries

For a surjective linear isometry `e : X ≃ₗᵢ[ℝ] Y`, the lattice
`latticeMap e ℒ` consists of the images of the vectors of `ℒ`.
The Voronoi cell of the image lattice is `e '' voronoi ℒ`, since
`e` preserves inner products and norms. This transports Voronoi
cells between a lattice span and its Euclidean coordinate space.
-/

namespace Submission.CellTransport

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The image lattice under a surjective linear isometry. -/
noncomputable def latticeMap (e : X ≃ₗᵢ[ℝ] Y) (ℒ : Submodule ℤ X) : Submodule ℤ Y :=
  Submodule.map ((e.toLinearEquiv.toLinearMap).restrictScalars ℤ) ℒ

/-- Membership in the transported lattice. -/
lemma mem_latticeMap (e : X ≃ₗᵢ[ℝ] Y) (ℒ : Submodule ℤ X) (z : Y) :
    z ∈ latticeMap e ℒ ↔ ∃ y : X, y ∈ ℒ ∧ (e : X → Y) y = z := by
  rw [latticeMap]
  exact Submodule.mem_map

/-- A surjective linear isometry takes the Voronoi cell of a lattice
onto the Voronoi cell of its image. -/
lemma voronoi_map (e : X ≃ₗᵢ[ℝ] Y) (ℒ : Submodule ℤ X) :
    voronoi (latticeMap e ℒ) = e '' voronoi ℒ := by
  ext z
  constructor
  · intro hz
    let x : X := (e.symm) z
    have hmem : x ∈ voronoi ℒ := by
      rw [mem_voronoi]
      intro y
      have hw : (e (y : X)) ∈ latticeMap e ℒ := by
        rw [latticeMap]
        exact Submodule.mem_map.mpr ⟨(y : X), y.2, by simp⟩
      have h := hz ⟨(e (y : X)), hw⟩
      have hz' : z = e x := by
        dsimp [x]
        exact (e.apply_symm_apply z).symm
      rw [hz'] at h
      rw [e.inner_map_map] at h
      rw [e.norm_map] at h
      exact h
    refine ⟨x, hmem, ?_⟩
    dsimp [x]
    exact (e.apply_symm_apply z)
  · rintro ⟨x, hx, hzx⟩
    rw [← hzx]
    rw [mem_voronoi]
    intro w
    have hwmem : (w : Y) ∈ latticeMap e ℒ := w.2
    rcases (mem_latticeMap e ℒ (w : Y)).1 hwmem with ⟨y, hy, hwy⟩
    have hxy : ⟪x, y⟫_ℝ ≤ ‖y‖ ^ 2 / 2 := by
      have hx' := hx
      rw [mem_voronoi] at hx'
      exact hx' ⟨y, hy⟩
    calc
      ⟪e x, (w : Y)⟫_ℝ = ⟪e x, e y⟫_ℝ := by rw [hwy]
      _ = ⟪x, y⟫_ℝ := by rw [e.inner_map_map]
      _ ≤ ‖y‖ ^ 2 / 2 := hxy
      _ = ‖e y‖ ^ 2 / 2 := by rw [e.norm_map]
      _ = ‖(w : Y)‖ ^ 2 / 2 := by rw [hwy]

end Submission.CellTransport
