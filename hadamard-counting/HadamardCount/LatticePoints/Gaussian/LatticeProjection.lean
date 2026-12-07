/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.Gaussian.LatticeInSubspace

/-!
# Projecting a lattice orthogonally to a subspace

`residualProjection V` is the orthogonal projection onto `Vᗮ`, and `projectedLattice L V`
is the image of `L`. If `L` is discrete and `L ∩ V` covers `V` within a bounded distance,
the projected lattice is discrete. It spans `Vᗮ` when `L` spans the space.
Squared covering radius bounds `B` for `L ∩ V` in `V` and `C` for the projection in
`Vᗮ` give a bound of `B + C` for `L`.
-/

public section

noncomputable section
open Set Module
open scoped InnerProductSpace
namespace HadamardCount.LatticePoints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The orthogonal projection onto `Vᗮ`. -/
@[expose]
def residualProjection (V : Submodule ℝ E) : E →ₗ[ℝ] Vᗮ where
  toFun x := ⟨x-V.orthogonalProjectionOnto x,
    Submodule.sub_starProjection_mem_orthogonal (K := V) x⟩
  map_add' x y := by apply Subtype.ext; simp; abel
  map_smul' c y := by apply Subtype.ext; simp [smul_sub]

@[simp] theorem residualProjection_latticeInSubspace (V : Submodule ℝ E) (v : V) :
    residualProjection V (v:E)=0 := by
  apply Subtype.ext
  change (v:E)-(V.orthogonalProjectionOnto v : E)=0
  rw [V.orthogonalProjectionOnto_mem_subspace_eq_self,sub_self]

theorem residualProjection_surjective (V:Submodule ℝ E) :
    Function.Surjective (residualProjection V) := by
  intro v
  refine ⟨(v:E),Subtype.ext ?_⟩
  change (v:E)-(V.orthogonalProjectionOnto v:E)=v
  rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal v.property]; simp

theorem inner_residualProjection (V:Submodule ℝ E) (v:Vᗮ) (x:E) :
    ⟪v,residualProjection V x⟫_ℝ=⟪(v:E),x⟫_ℝ := by
  change ⟪(v:E),x-(V.orthogonalProjectionOnto x:E)⟫_ℝ=_
  rw [inner_sub_right,
    (Submodule.mem_orthogonal' _ _).mp v.property _ (V.orthogonalProjectionOnto x).property,
    sub_zero]

/-- The projection of `L` onto `Vᗮ`. -/
@[expose]
def projectedLattice (L:Submodule ℤ E) (V:Submodule ℝ E) : Submodule ℤ Vᗮ :=
  L.map ((residualProjection V).restrictScalars ℤ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem discrete_of_finite_closedBall (P:Submodule ℤ E)
    (hf : (Metric.closedBall (0:E) 1 ∩ (P:Set E)).Finite) : DiscreteTopology P := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  let S := (Metric.closedBall (0:E) 1 ∩ (P:Set E)) \ {0}
  have hS : IsClosed S := (hf.sdiff (t:={0})).isClosed
  have hopen : IsOpen (((↑):P→E) ⁻¹' (Metric.ball (0:E) 1 \ S)) :=
    (Metric.isOpen_ball.sdiff hS).preimage continuous_subtype_val
  convert hopen using 1
  ext x
  constructor
  · rintro rfl
    simp [S]
  · rintro ⟨hb,hn⟩
    by_contra hx
    have hxn : (x:E)≠0 := by intro hh; exact hx (Set.mem_singleton_iff.mpr (Subtype.ext hh))
    exact hn ⟨⟨Metric.ball_subset_closedBall hb,x.property⟩,hxn⟩

/-- Let `L` be discrete and suppose that every point of `V` lies within distance `R` of
`L ∩ V`. The projection of `L` onto `Vᗮ` is discrete because each point in its unit
ball is the projection of a point of `L` in a bounded set. -/
theorem projectedLattice_discrete_of_subspace_cover (L:Submodule ℤ E) [DiscreteTopology L]
    (V:Submodule ℝ E) (R:ℝ)
    (hcover : ∀u:V, ∃z:V, z∈latticeInSubspace L V ∧ ‖z+u‖≤R) :
    DiscreteTopology (projectedLattice L V) := by
  let P := residualProjection V
  let G := (Metric.closedBall (0:E) (1+R) ∩ (L:Set E))
  have hG : G.Finite := by
    have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
    change (Metric.closedBall (0:E) (1+R) ∩ (L.toAddSubgroup:Set E)).Finite
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall
      (@AddSubgroup.isClosed_of_discreteTopology _ _ _ _ _ L.toAddSubgroup inferInstance)
  apply discrete_of_finite_closedBall
  apply (hG.image P).subset
  rintro p ⟨hb,⟨w,hw,hpw⟩⟩
  change P w=p at hpw
  have hpn : ‖P w‖≤1 := by rw [hpw]; simpa only [Metric.mem_closedBall,
    dist_zero_right] using hb
  obtain ⟨z,hz,hr⟩ := hcover (V.orthogonalProjectionOnto w)
  refine ⟨w+(z:E),⟨?_,L.add_mem hw hz⟩,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    have hdecomp : w+(z:E) = (P w:E)+((z:E)+(V.orthogonalProjectionOnto w:E)) := by
      change _=(w-(V.orthogonalProjectionOnto w:E))+_; abel
    rw [hdecomp]
    exact (norm_add_le _ _).trans (add_le_add hpn hr)
  · rw [map_add]; change P w+residualProjection V (z:E)=p
    rw [residualProjection_latticeInSubspace,add_zero,hpw]

/-- If `L` spans the space, its projection spans `Vᗮ`. -/
theorem projectedLattice_spans (L:Submodule ℤ E) (V:Submodule ℝ E)
    (hspan : Submodule.span ℝ (L:Set E)=⊤) :
    Submodule.span ℝ (projectedLattice L V:Set Vᗮ)=⊤ := by
  have hset : (projectedLattice L V:Set Vᗮ) = (residualProjection V) '' (L:Set E) := rfl
  rw [hset,←Submodule.map_span,hspan,Submodule.map_top,LinearMap.range_eq_top]
  exact residualProjection_surjective V

/-- If `L ∩ V` covers `V` within squared distance `B` and the projected lattice covers `Vᗮ`
within squared distance `C`, then `L` covers the space within squared distance `B + C`. -/
theorem cover_sq_of_subspace_projection (L:Submodule ℤ E) (V:Submodule ℝ E) (B C:ℝ)
    (hb : ∀u:V, ∃z:V, z∈latticeInSubspace L V ∧ ‖z+u‖^2≤B)
    (hc : ∀u:Vᗮ, ∃z:Vᗮ, z∈projectedLattice L V ∧ ‖z+u‖^2≤C) (x:E) :
    ∃z:E,z∈L ∧ ‖z+x‖^2≤B+C := by
  let P := residualProjection V
  obtain ⟨p,⟨w,hw,hp⟩,hbound⟩ := hc (P x)
  change P w=p at hp
  let u := V.orthogonalProjectionOnto (w+x)
  obtain ⟨z,hz,hB⟩ := hb u
  refine ⟨w+(z:E),L.add_mem hw hz,?_⟩
  have hP : ‖P (w+x)‖^2≤C := by rw [map_add,hp]; exact hbound
  have hdecomp : w+(z:E)+x = ((z+u:V):E)+(P (w+x):E) := by
    change _=((z:E)+(V.orthogonalProjectionOnto (w+x):E))+((w+x)-(V.orthogonalProjectionOnto
      (w+x):E))
    abel
  rw [hdecomp,norm_add_sq_real,
    (Submodule.mem_orthogonal _ _).mp (P (w+x)).property _ (z+u).property,
    mul_zero,add_zero]
  exact add_le_add hB hP

end HadamardCount.LatticePoints
