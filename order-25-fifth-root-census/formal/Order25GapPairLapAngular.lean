module

public import Order25GapPairLapShift
import Order25LinesEntries

public section

/- Physical angular transfer at every nonzero clock on the named
   shifted triples. Equality of a polynomial is not inferred from dimension. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone tone_sub tone_add)
open Spectral (Grid unroll action)
open scoped ComplexConjugate

theorem full_action (d : Sheet) (w : Fˣ) (x : Spectral.Vector) :
    unroll (action (angular phase (matrix d) w) x) =
      actOn (raw d w.val) (unroll x) := by
  let D := matrix d
  have cell (i j : Grid) : angular phase (matrix d) w i j =
      rectangle (raw d w.val) i.1 i.2 j.1 j.2 := by
    rw [positive_angle]
    change (25:ℂ)⁻¹ * tone (w.val *
      (D i.1 j.2 + D j.1 i.2 - D i.1 i.2 - D j.1 j.2)) =
      tone (w.val * D i.1 j.2) * tone (w.val * D j.1 i.2) *
        conj (tone (w.val * D i.1 i.2) * tone (w.val * D j.1 j.2)) / 25
    have angle : w.val * (D i.1 j.2 + D j.1 i.2 - D i.1 i.2 - D j.1 j.2) =
        (w.val * D i.1 j.2 + w.val * D j.1 i.2) -
        (w.val * D i.1 i.2 + w.val * D j.1 j.2) := by ring
    rw [angle,tone_sub,tone_add,tone_add,div_eq_mul_inv]
    exact mul_comm _ _
  apply Matrix.ext
  intro i j
  change (∑ y : Grid, angular phase (matrix d) w (i,j) y * x y) = _
  simp only [cell]
  rw [Fintype.sum_prod_type]; rfl

/-- Conjugate the diagonal mode rephasing by the blockwise Fourier transform on velocities. -/
def changeFrame (z : Params) (u : F) : V ≃ₗ[ℂ] V :=
  frame.symm.trans ((tiltMap z u).trans frame)

theorem change_action (z : Params) (u : F) (hu : u ≠ 0) (X : V) :
    changeFrame z u (actOn (raw (small z) u) X) =
      actOn (board false u) (changeFrame z u X) := by
  have e := on_input (small z) u hu (pack X)
  rw [unpack_pack] at e
  change unpack (tiltMap z u (pack (actOn (raw (small z) u) X))) =
    actOn (board false u) (unpack (tiltMap z u (pack X)))
  rw [e,pack_unpack,conjugacy z u hu,all_input false u hu]

theorem shifted_match (z : Params) (w : Fˣ) :
    (angular phase (shifted z) w).charpoly = (angular phase mate w).charpoly := by
  rw [← shifted_slot z,← mate_slots,on_slots]
  let U := unroll.trans ((changeFrame z w.val).trans unroll.symm)
  have eq (x : Spectral.Vector) : unroll (U x) = changeFrame z w.val (unroll x) :=
    unroll.apply_symm_apply (changeFrame z w.val (unroll x))
  apply Spectral.transfer _ _ U
  intro x
  apply unroll.injective
  rw [eq,full_action,change_action z w.val w.ne_zero,Spectral.applied,eq]

theorem shifted_domain (z : Params) :
    domain phase physicalB physicalR physicalC (shifted z) := by
  obtain ⟨gr,r⟩ := shifted_gram z
  apply (positive_domain _).mpr
  refine ⟨gr,Or.inl r,?_⟩
  rw [← positive_angle,shifted_match]
  exact mate_out

theorem shifted_result (z : Params) :
    domain phase physicalB physicalR physicalC (shifted z) ∧
    defect ℝ phase (shifted z) = 64 ∧
    defect ℚ phase (shifted z) = (if z=(0,0,0) then 40 else 16) ∧
    (∀ w, (angular phase (shifted z) w).charpoly = (angular phase mate w).charpoly) ∧
    (signed phase (shifted z) = 48 ↔ z ≠ (0,0,0)) := by
  refine ⟨shifted_domain z,real_values z,rational_values z,shifted_match z,?_⟩
  rw [shifted_signed]
  by_cases h : z=(0,0,0)
  · rw [ite_eq_left h]
    exact ⟨fun bad => False.elim ((show (24:ℤ) ≠ 48 by decide) bad),fun n => (n h).elim⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ => h,fun _ => rfl⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
