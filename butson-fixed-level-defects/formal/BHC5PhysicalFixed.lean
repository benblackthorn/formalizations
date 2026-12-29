module

public import BHC5PairedEntry
public import BHC5WordFixed

public section

/-! Exact systems on regrouped ordered coordinates, for each r. No
simultaneous-automorphism descent theorem is being postulated here. -/

noncomputable section
open BHP3Rect
namespace Butson.SheetMeasure.Physical

open Moments
variable {q : ℕ} [NeZero q]

/-- Berezin matrix of the twisted product in seed-cell and Fourier-cell coordinates. -/
@[expose] def onCells (χ : Phase ℂ) (ξ : ℂ) (u : (ZMod q)ˣ) :
    Matrix (Site × Partial.Sites q) (Site × Partial.Sites q) ℂ :=
  Matrix.of fun x y => rectangle (raised χ ξ u) (cells q x) (cells q y)

variable {D P : Type*} [Group D] [Group P] [TopologicalSpace D] [TopologicalSpace P]
    [IsTopologicalGroup D] [IsTopologicalGroup P]
    (χ : Phase ℂ) (h : 5 ∣ q) {ξ : ℂ} (hz : IsPrimitiveRoot ξ q)
    (hq : (q : ℂ) ≠ 0) (B : (ZMod 5)ˣ → D) (T : P)
    (A : D →* Matrix Site Site ℂ) (W : P →* Matrix (Partial.Sites q) (Partial.Sites q) ℂ)
    (ca : ∀ i j, Continuous fun g => A g i j)
    (cw : ∀ i j, Continuous fun t => W t i j)
    (seed : ∀ u, A (B u) = literal χ (10 : ℂ)⁻¹ (u : F))
    (clock : W T = Partial.T q ξ)

include hz hq ca cw seed clock in
theorem chosen_units (U : Set (ZMod q)ˣ) (r : ℕ)
    (v : (Fin r → Site × Partial.Sites q) → ℂ) :
    v ∈ fixed ((tensor r).comp (onLift (words (pair h B T '' U)) A W)) ↔
      ∀ u ∈ U, (tensor r (onCells χ ξ u)).mulVec v = v := by
  have cont : ∀ i j, Continuous fun x => productAction A W x i j :=
    fun i j => ((ca i.1 j.1).comp continuous_fst).mul ((cw i.2 j.2).comp continuous_snd)
  have entry (u : (ZMod q)ˣ) : productAction A W (pair h B T u) = onCells χ ξ u :=
    Matrix.ext (paired_entry χ h hz hq B T A W seed clock u)
  rw [onLift, letters_iff (productAction A W) cont]
  constructor
  · intro f u hu
    rw [← entry]
    exact f _ ⟨u, hu, rfl⟩
  · rintro f _ ⟨u, hu, rfl⟩
    rw [entry]
    exact f u hu

include h hz hq ca cw seed clock in
theorem cyclic_fixed (r : ℕ) (v : (Fin r → Site × Partial.Sites q) → ℂ) :
    v ∈ fixed ((tensor r).comp (onLift (words {(B 1, T)}) A W)) ↔
      (tensor r (onCells χ ξ (1 : (ZMod q)ˣ))).mulVec v = v := by
  have e := chosen_units χ h hz hq B T A W ca cw seed clock {1} r v
  rw [Set.image_singleton, at_one] at e
  simpa only [Set.mem_singleton_iff, forall_eq] using e

include hz hq ca cw seed clock in
theorem joint_fixed (r : ℕ) (v : (Fin r → Site × Partial.Sites q) → ℂ) :
    v ∈ fixed ((tensor r).comp (onLift (words (Set.range (pair h B T))) A W)) ↔
      ∀ u : (ZMod q)ˣ, (tensor r (onCells χ ξ u)).mulVec v = v := by
  have e := chosen_units χ h hz hq B T A W ca cw seed clock Set.univ r v
  rw [Set.image_univ] at e
  simpa only [Set.mem_univ, true_implies] using e

end Butson.SheetMeasure.Physical
end
