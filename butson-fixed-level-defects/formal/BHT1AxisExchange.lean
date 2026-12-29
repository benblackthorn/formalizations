module

public import BHT1AxisVelocity
public import BHT1PairVelocity
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Instances.Matrix

public section

/- Both range topologies are the physical one. The inverse differential is
   only asserted on physical velocities, not on arbitrary matrix directions. -/
namespace Butson.TensorScale.Micro

open Filter
open scoped Topology Matrix.Norms.Operator

variable {G : Type*} [Group G] {J : Type} [Fintype J] [DecidableEq J]
local notation "MX" => Matrix J J ℂ
local notation "PM" => Matrix (J × J) (J × J) ℂ

theorem physical_embeddings [TopologicalSpace G] [CompactSpace G] (A : G →* MX)
    (ca : ∀ i j, Continuous fun g => A g i j)
    (ones : ∀ g, (A g).mulVec (fun _ => (1 : ℂ)) = fun _ => 1)
    (faithful : Function.Injective A) :
    Topology.IsClosedEmbedding A ∧ Topology.IsClosedEmbedding (pairAction A) := by
  have c : Continuous A := continuous_matrix ca
  have p : Continuous (pairAction A) := continuous_matrix (pair_continuous A ca)
  have pinj : Function.Injective (pairAction A) := by
    intro g h eq
    apply faithful
    exact (readPair_action A ones g).symm.trans
      ((congrArg readPair eq).trans (readPair_action A ones h))
  exact ⟨c.isClosedEmbedding faithful, p.isClosedEmbedding pinj⟩

theorem pair_velocity (A : G →* MX)
    (ones : ∀ g, (A g).mulVec (fun _ => (1 : ℂ)) = fun _ => 1)
    {X : MX} (hx : velocity A X) :
    velocity (pairAction A) (pushPair X) ∧ readPair (pushPair X) = X := by
  obtain ⟨γ, base, inside, dγ⟩ := hx
  have dp := couple_post base dγ
  have back : (fun t => readPair (couple (γ t))) =ᶠ[𝓝 (0 : ℝ)] γ := by
    refine inside.mono ?_
    rintro t ⟨g,hg⟩
    change readPair (couple (γ t)) = γ t
    rw [← hg, couple_action, readPair_action A ones]
  refine ⟨⟨fun t => couple (γ t), ?_, ?_, dp⟩,
    (linear_post readPair dp).unique (dγ.congr_of_eventuallyEq back)⟩
  · change couple (γ 0) = 1
    rw [base, couple_one]
  · refine inside.mono ?_
    rintro t ⟨g,hg⟩
    exact ⟨g, (couple_action A g).symm.trans (congrArg couple hg)⟩

theorem unpair_velocity (A : G →* MX)
    (ones : ∀ g, (A g).mulVec (fun _ => (1 : ℂ)) = fun _ => 1)
    {Y : PM} (hy : velocity (pairAction A) Y) :
    velocity A (readPair Y) ∧ pushPair (readPair Y) = Y := by
  obtain ⟨γ, base, inside, dγ⟩ := hy
  have dr := linear_post readPair dγ
  have atone : readPair (γ 0) = 1 := by
    have h := readPair_action A ones (1 : G)
    rw [map_one (pairAction A), map_one A] at h
    rw [base, h]
  have back : (fun t => couple (readPair (γ t))) =ᶠ[𝓝 (0 : ℝ)] γ := by
    refine inside.mono ?_
    rintro t ⟨g,hg⟩
    change couple (readPair (γ t)) = γ t
    rw [← hg, readPair_action A ones, couple_action]
  refine ⟨⟨fun t => readPair (γ t), atone, ?_, dr⟩,
    (couple_post (γ := fun t => readPair (γ t)) atone dr).unique (dγ.congr_of_eventuallyEq back)⟩
  refine inside.mono ?_
  rintro t ⟨g,hg⟩
  exact ⟨g, (readPair_action A ones g).symm.trans (congrArg readPair hg)⟩

section
variable [TopologicalSpace G] (A : G →* Matrix J J ℂ)
    (ones : ∀ g, (A g).mulVec (fun _ => (1 : ℂ)) = fun _ => 1)
    (top : Topology.IsClosedEmbedding A ∧ Topology.IsClosedEmbedding (pairAction A))

include ones top in
theorem pair_axis (X : MX) (hx : X ∈ axes A) :
    pushPair X ∈ axes (pairAction A) ∧ readPair (pushPair X) = X := by
  have h := pair_velocity A ones ((axes_iff_velocity A top.1.isClosed_range X).mp hx)
  exact ⟨(axes_iff_velocity (pairAction A) top.2.isClosed_range (pushPair X)).mpr h.1, h.2⟩

include ones top in
theorem unpair_axis (Y : PM) (hy : Y ∈ axes (pairAction A)) :
    readPair Y ∈ axes A ∧ pushPair (readPair Y) = Y := by
  have h := unpair_velocity A ones
    ((axes_iff_velocity (pairAction A) top.2.isClosed_range Y).mp hy)
  exact ⟨(axes_iff_velocity A top.1.isClosed_range (readPair Y)).mpr h.1, h.2⟩

/-- Identify the infinitesimal directions of the paired action with those of the original action. -/
noncomputable def exchange : ↥(axes (pairAction A)) ≃ₗ[ℝ] ↥(axes A) where
  toFun y := ⟨readPair y.val, (unpair_axis A ones top y.val y.property).1⟩
  invFun x := ⟨pushPair x.val, (pair_axis A ones top x.val x.property).1⟩
  left_inv y := Subtype.ext (unpair_axis A ones top y.val y.property).2
  right_inv x := Subtype.ext (pair_axis A ones top x.val x.property).2
  map_add' x y := Subtype.ext (map_add readPair x.val y.val)
  map_smul' c x := Subtype.ext (map_smul readPair c x.val)
end

end Butson.TensorScale.Micro
