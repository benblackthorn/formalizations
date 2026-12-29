module

public import BHSecantPhysicalFrame
public import BHSecantPhysicalGram

import BHT1LiteralGram
import BHC5RowFixed
import BHC5RealRows

/-! A single change of coordinates turns every twisted row equation into
invariance under the corresponding step. The same coefficient vector is used
for all units in the rational dimension calculation. -/

public section

namespace Butson.Secant.Orbit

open SheetMeasure DirectionLaw DirectionLaw.Modes TensorScale.Literal
open BHP3Rect.Numbered (rows)

noncomputable section

variable {p : ℕ} [Fact p.Prime] (F : Family p) (u : (ZMod p)ˣ)

private theorem step_injective : Function.Injective (step F u) := by
  rintro ⟨t, l, h, d⟩ ⟨r, k, g, b⟩ he
  simp only [step, Prod.mk.injEq] at he
  obtain ⟨ht, hl, rfl, hd⟩ := he
  have lk : l = k := sub_left_inj.mp hl
  subst k
  unfold sendD at hd
  rw [ht] at hd
  have tr : t = r := (F (sendL u l h)).injective
    (sub_left_inj.mp (mul_left_cancel₀ u.ne_zero hd))
  subst r
  have db : d = b := mul_left_cancel₀ u⁻¹.ne_zero
    (sub_right_inj.mp ((F l).symm.injective ht))
  rw [db]

/-- The physical rectangle fixes a synthesis precisely when the coefficients
are constant along forward steps. -/
theorem fixed_iff (f : State p → ℂ) :
    (rectangle (Cyclo.twist (seed (positive p) F) u)).mulVec (frame p f) = frame p f ↔
      ∀ s, f (step F u s) = f s := by
  let e := Equiv.ofBijective (step F u)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨step_injective F u, rfl⟩)
  have moved : (rectangle (Cyclo.twist (seed (positive p) F) u)).mulVec (frame p f) =
      frame p (f ∘ e.symm) := by
    rw [frame_apply, frame_apply, Matrix.mulVec_mulVec]
    funext z
    refine Eq.trans ?_ (Equiv.sum_comp e (fun s => synthesis p z s * f (e.symm s)))
    refine Finset.sum_congr rfl fun s _ => ?_
    exact congrArg₂ (· * ·) (synthesis_step F u z s) (congrArg f (e.symm_apply_apply s)).symm
  rw [moved, (frame p).injective.eq_iff, funext_iff]
  constructor
  · intro h x
    exact (h (e x)).symm.trans (congrArg f (e.symm_apply_apply _))
  · intro h x
    exact (h (e.symm x)).symm.trans (congrArg f (e.apply_symm_apply _))

/-- Place the synthesized entries in the matrix of phase velocities. -/
private def velocities (p : ℕ) [Fact p.Prime] :
    (State p → ℂ) ≃ₗ[ℂ] Matrix (Axis p) (Axis p) ℂ :=
  (frame p).trans (BHP3Rect.Stack.flatten (Axis p) ℂ).symm

private theorem twist_rows (f : State p → ℂ) :
    velocities p f ∈ rows (RingHom.id ℂ) (Cyclo.twist (seed (positive p) F) u) ↔
      ∀ s, f (step F u s) = f s := by
  have h := all_balanced (positive_primitive p) (seed_entries F) (seed_balanced F) u
  rw [Physical.row_fixed h]
  exact fixed_iff F u f

private theorem rank_transfer (U : Set (ZMod p)ˣ)
    (T : Submodule ℂ (Matrix (Axis p) (Axis p) ℂ))
    (h : ∀ f, velocities p f ∈ T ↔ f ∈ values F U) :
    Module.finrank ℂ T = Module.finrank ℂ (values F U) := by
  have e : Submodule.map (velocities p).toLinearMap (values F U) = T := by
    ext y
    obtain ⟨f, rfl⟩ := (velocities p).surjective y
    constructor
    · rintro ⟨g, hg, he⟩
      obtain rfl := (velocities p).injective he
      exact (h _).mpr hg
    · intro hf
      exact ⟨f, (h f).mp hf, rfl⟩
  exact ((velocities p).ofSubmodules _ _ e).finrank_eq.symm

/-- The untwisted equations use the positive unit, and the rational equations
use all units simultaneously on one vector of coefficients. -/
theorem seed_ranks :
    Module.finrank ℝ (rows Complex.ofRealHom (seed (positive p) F)) =
      Module.finrank ℂ (values F {1}) ∧
    Module.finrank ℚ (rows (Rat.castHom ℂ) (seed (positive p) F)) =
      Module.finrank ℂ (values F Set.univ) := by
  constructor
  · rw [Cyclo.real_dimension]
    apply rank_transfer
    intro f
    have one := twist_rows F 1 f
    rw [one_twist (seed_entries F)] at one
    rw [one]
    constructor
    · intro hf v hv
      obtain rfl := Set.mem_singleton_iff.mp hv
      exact hf
    · intro hf
      exact hf 1 (Set.mem_singleton _)
  · rw [Cyclo.rational_dimension (positive_primitive p) _ (seed_entries F)]
    apply rank_transfer
    intro f
    constructor
    · intro hf v _
      exact (twist_rows F v f).mp (hf v)
    · intro hf v
      exact (twist_rows F v f).mpr (hf v (Set.mem_univ _))

end

end Butson.Secant.Orbit
