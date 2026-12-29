module

public import Cyc22EraseSegreFlatKernel
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Cyc22EraseSegreSpecialIso

public section

/- The same lifted basis in every fibre where Q(t) is nonzero.
   No regularity of s−t is assumed. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.FibreBasis
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {ι : Type} [Fintype ι]

variable {q a : ℂ}

theorem frame_size (s z : R) (B : ι → R) (special : Frame s B) (current : Frame z B) :
    Module.Finite ℂ (Fibre s) ∧ Module.Finite ℂ (Fibre z) ∧
      Module.finrank ℂ (Fibre z) = Module.finrank ℂ (Fibre s) := by
  exact ⟨Module.Finite.of_surjective (combine (atSlot s B)) special.2,
    Module.Finite.of_surjective (combine (atSlot z B)) current.2,
    (coordinates z B current).finrank_eq.symm.trans (coordinates s B special).finrank_eq⟩

/-- The very same B represents a basis of the original special algebra
    and of each translated quotient in the open. No numeric target. -/
theorem constant_fibres (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (ok : Allowed q a) :
    let d := finalPlane q a
    let s := (d.moving q).s
    ∃ (Q : Param) (B : Fin (Module.finrank ℂ (d.Special q)) → Track d q),
      ev (0:ℂ) Q = 1 ∧ Frame s B ∧ Module.Finite ℂ (d.Special q) ∧
      ∀ t : ℂ, ev t Q ≠ 0 →
        Frame (translated s t) B ∧ Module.Finite ℂ (Fibre (translated s t)) ∧
          Module.finrank ℂ (Fibre (translated s t)) = Module.finrank ℂ (d.Special q) := by
  let d := finalPlane q a
  let s := (d.moving q).s
  obtain ⟨B,Q,basis,q0,cover,free⟩ := lifted hq rad k₀ ok
  refine ⟨Q,B,q0,basis,(final_data hq rad k₀ ok).2.2.2,?_⟩
  intro t nz
  have current := slice_frame cover free nz
  exact ⟨current,(frame_size s (translated s t) B basis current).2⟩

/-- Q was chosen before the arbitrary localization and its open target.
    This keeps the actual quotient on every representative. -/
theorem second_open (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (ok : Allowed q a) :
    let d := finalPlane q a
    let s := (d.moving q).s
    ∃ Q : Param, ev (0:ℂ) Q = 1 ∧
      (∀ t : ℂ, ev t Q ≠ 0 →
        Module.Finite ℂ (Fibre (translated s t)) ∧
          Module.finrank ℂ (Fibre (translated s t)) = Module.finrank ℂ (d.Special q)) ∧
      ∀ {T : Type} [CommRing T] [Algebra ℂ T] {ρ : Track d q →ₐ[ℂ] T},
        Principal ρ (ev s Q) →
        ∃ e : d.Special q ≃ₐ[ℂ] Fibre (ρ s), ∀ x, e (specialize s x) = specialize (ρ s) (ρ x) := by
  obtain ⟨Q,_,q0,_,_,all⟩ := constant_fibres hq rad k₀ ok
  refine ⟨Q,q0,fun t ht => (all t ht).2,?_⟩
  intro T _ _ ρ loc
  exact special_iso loc q0

end Plane.Interior.Spread.FibreBasis
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
