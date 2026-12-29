module

public import Order25GapPairOrdinary

public section

/- Original angular labels are two site indices. Reordering both
   leaves the single-unit characteristic polynomial unchanged. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open Spectral (Grid Mat)

/-- Pull back complex velocity coordinates by the permutation of matrix entries. -/
def gridPull (P : Equiv.Perm Grid) : Spectral.Vector ≃ₗ[ℂ] Spectral.Vector where
  toFun x i := x (P i)
  invFun y i := y (P.symm i)
  left_inv x := by
    funext i
    change x (P (P.symm i)) = x i
    rw [P.apply_symm_apply]
  right_inv y := by
    funext i
    change y (P.symm (P i)) = y i
    rw [P.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem same_grid (M N : Mat) (P : Equiv.Perm Grid)
    (e : ∀ i j, N i j = M (P i) (P j)) : M.charpoly = N.charpoly := by
  apply Spectral.transfer _ _ (gridPull P)
  intro x
  funext i
  let f := fun j => M (P i) j * x j
  change (∑ j, f j) = ∑ j, N i j * x (P j)
  rw [← Equiv.sum_comp P f]
  exact Finset.sum_congr rfl fun j _ => congrArg (fun t : ℂ => t*x (P j)) (e i j).symm

theorem compare_angular {A B : EMatrix} (h : Compare A B) (w : Fˣ) :
    (angular phase A w).charpoly = (angular phase B w).charpoly := by
  obtain ⟨r,t,a,b,e⟩ := compare_iff.mp h
  rw [positive_angle A w,positive_angle B w]
  apply same_grid _ _ (Equiv.prodCongr r t)
  intro i j
  change (25:ℂ)⁻¹ * phase (w.val * (B i.1 j.2+B j.1 i.2-B i.1 i.2-B j.1 j.2)) =
    (25:ℂ)⁻¹ * phase (w.val * (A (r i.1) (t j.2)+A (r j.1) (t i.2) -
      A (r i.1) (t i.2)-A (r j.1) (t j.2)))
  rw [e i.1 j.2,e j.1 i.2,e i.1 i.2,e j.1 j.2]
  apply congrArg (fun c : F => (25:ℂ)⁻¹ * phase (w.val*c))
  ring

theorem flip_angular (A : EMatrix) (w : Fˣ) :
    (angular phase A w).charpoly = (angular phase (transposed A) w).charpoly := by
  rw [positive_angle A w,positive_angle (transposed A) w]
  apply same_grid _ _ (Equiv.prodComm Axis Axis)
  intro i j
  change (25:ℂ)⁻¹ * phase (w.val * (A j.2 i.1+A i.2 j.1-A i.2 i.1-A j.2 j.1)) =
    (25:ℂ)⁻¹ * phase (w.val * (A i.2 j.1+A j.2 i.1-A i.2 i.1-A j.2 j.1))
  rw [add_comm (A j.2 i.1) (A i.2 j.1)]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected
end
