-- Modified for the Hadamard counting supplement. The product-cell argument uses the primitive sublattice condition.
-- Modified for the Hadamard counting supplement. Remove discreteness of `ℒ₁` and `ℒ`
-- from `voronoi_interior_disjoint`.
-- Redundant public imports removed for the Hadamard counting supplement.
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.Intrinsic
public import Submission.FundBody

@[expose] public section

open Module Real MeasureTheory
open scoped Real BigOperators InnerProductSpace RealInnerProductSpace Pointwise
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

/-! # Translate disjointness of the product Voronoi cell

Let `ℒ₁` be a primitive sublattice of `ℒ` and let `Q` be the orthogonal
projection of `ℒ` onto the complement of the real span of `ℒ₁`.
Assume `Q` and `ℒ₁ ⊔ Q` are discrete, `ℒ₁` and `Q` are orthogonal,
and `Q` spans the complement. The interior of the Voronoi cell of
`ℒ₁ ⊔ Q` is disjoint from each nonzero translate of the cell by `ℒ`.

In a putative intersection with the translate by `y`, the orthogonal
projections give an intersection of the intrinsic cell of `Q` with its
projected translate. The transport uses the isometry between the equal
subspaces. Intrinsic translate disjointness forces the projection of `y`
to be zero. Primitivity then gives `y ∈ ℒ₁`, and translate disjointness in
`ℒ₁ ⊔ Q` rules out the original intersection. -/

namespace Submission.Disjointness

noncomputable section

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "VC" => Submission.Voronoi.voronoi
local notation "W" => Submission.QuotientLattice.realSpan

/-- The Sᗮ-component of a difference is the difference of the components. -/
lemma phiOf_symmP_component₂_sub (S : Submodule ℝ E) (a b : E) :
    (Submission.FundBody.phiOf_symmP S (a - b)).2 = (Submission.FundBody.phiOf_symmP S a).2 - (Submission.FundBody.phiOf_symmP S b).2 := by
  apply Subtype.ext
  have h1 (z : E) : (((Submission.FundBody.phiOf_symmP S z).2 : ↥(Sᗮ)) : E) = z - S.starProjection z := by
    dsimp [Submission.FundBody.phiOf_symmP]
    simp [Submission.FundBody.phiOf_symmP_w, Submodule.coe_orthogonalProjectionOnto_apply]
  change (((Submission.FundBody.phiOf_symmP S (a - b)).2 : ↥(Sᗮ)) : E) =
    ((((Submission.FundBody.phiOf_symmP S a).2 : ↥(Sᗮ)) - (Submission.FundBody.phiOf_symmP S b).2) : E)
  rw [h1 (a - b), h1 a, h1 b]
  simp
  abel

/-- The Sᗮ-component of a point of the sum-set lies in the second summand. -/
lemma sum_component_mem (S : Submodule ℝ E) (C₁ : Set (↥S)) (C₂ : Set (↥(Sᗮ)))
    {x : E} (hx : x ∈ {x : E | ∃ u ∈ C₁, ∃ v ∈ C₂, (u : E) + (v : E) = x}) :
    (Submission.FundBody.phiOf_symmP S x).2 ∈ C₂ := by
  rcases hx with ⟨u, hu, v, hv, hxuv⟩
  have hφ : Submission.FundBody.phiOf S (u, v) = x := by
    dsimp [Submission.FundBody.phiOf]
    exact hxuv
  have hx2 : (Submission.FundBody.phiOf_symmP S x).2 = v := by
    calc
      (Submission.FundBody.phiOf_symmP S x).2 = (Submission.FundBody.phiOf_symmP S (Submission.FundBody.phiOf S (u, v))).2 := by rw [hφ]
      _ = ((u, v) : ↥S × ↥(Sᗮ)).2 := by rw [Submission.FundBody.phiOf_symmP_symm_apply S (u, v)]
      _ = v := rfl
  rw [hx2]
  exact hv

/-- Let `f` be a surjective linear isometry that maps `C` onto `D`.
If the interior of `D` is disjoint from `f a +ᵥ D`, then the interior of
`C` is disjoint from `a +ᵥ C`. -/
lemma disjoint_image_transport {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] (f : A ≃ₗᵢ[ℝ] B) {C : Set A} {D : Set B}
    (hCD : f '' C = D) {a : A}
    (hD : Disjoint (interior D) (((f a : B) +ᵥ D))) :
    Disjoint (interior C) (((a : A) +ᵥ C)) := by
  rw [Set.disjoint_left]
  intro x hxI hxT
  have fxI : (f x) ∈ interior D := by
    have himg : (f '' interior C) = interior (f '' C) :=
      (Homeomorph.image_interior (f.toHomeomorph) C)
    have hmem : f x ∈ f '' interior C := ⟨x, hxI, rfl⟩
    rw [himg, hCD] at hmem
    exact hmem
  have fxT : (f x) ∈ ((f a : B) +ᵥ D) := by
    rw [Set.mem_vadd_set]
    rcases (Set.mem_vadd_set.mp hxT) with ⟨c, hc, hxac⟩
    refine ⟨f c, ?_, ?_⟩
    · rw [← hCD]
      exact ⟨c, hc, rfl⟩
    · change (f a : B) + (f c : B) = f x
      rw [← f.map_add]
      exact congrArg (fun z : A => (f : A → B) z) hxac
  exact (Set.disjoint_left.mp hD) fxI fxT

/-- Translate-disjointness of the ambient Voronoi cell restricted to an orthogonal
complement: for a lattice `ℒ₂` whose real span is `W₁ᗮ`, the in-complement cell has
interior disjoint from translates by nonzero lattice points. -/
theorem compl_cell_disjoint_of_mem (ℒ₂ : Submodule ℤ E) [DiscreteTopology ℒ₂]
    {W₁ : Submodule ℝ E} (hR : W ℒ₂ = W₁ᗮ) :
    ∀ q : ↥(W₁ᗮ), q ≠ 0 → (q : E) ∈ ℒ₂ → Disjoint
      (interior {v : ↥(W₁ᗮ) | (v : E) ∈ VC (ℒ := ℒ₂)})
      (((q : ↥(W₁ᗮ)) +ᵥ {v : ↥(W₁ᗮ) | (v : E) ∈ VC (ℒ := ℒ₂)})) := by
  classical
  intro q hq0 hqmem
  let f : ↥(W₁ᗮ) ≃ₗᵢ[ℝ] ↥(W ℒ₂) := Submission.FundBody.subCast (W₁ᗮ) (W ℒ₂) hR.symm
  let C : Set (↥(W₁ᗮ)) := {v : ↥(W₁ᗮ) | (v : E) ∈ VC (ℒ := ℒ₂)}
  let D : Set (↥(W ℒ₂)) := {z : ↥(W ℒ₂) | (z : E) ∈ VC (ℒ := ℒ₂)}
  have hCD : f '' C = D := by
    dsimp [C, D]
    ext z
    constructor
    · rintro ⟨v, hv, hz⟩
      have hzE : (z : E) = (v : E) := by
        rw [← hz]
        exact Submission.FundBody.subCast_apply (W₁ᗮ) (W ℒ₂) hR.symm v
      change (z : E) ∈ VC (ℒ := ℒ₂)
      rw [hzE]
      exact hv
    · intro hz
      let v : ↥(W₁ᗮ) := (f.symm) z
      refine ⟨v, ?_, ?_⟩
      · have hvE : (v : E) = (z : E) := by
          dsimp [v, f]
          calc
            (((Submission.FundBody.subCast (W₁ᗮ) (W ℒ₂) hR.symm).symm z : ↥(W₁ᗮ)) : E)
                = (((Submission.FundBody.subCast (W₁ᗮ) (W ℒ₂) hR.symm)
                    ((Submission.FundBody.subCast (W₁ᗮ) (W ℒ₂) hR.symm).symm z) : ↥(W ℒ₂)) : E) := by
                    rw [← Submission.FundBody.subCast_apply (W₁ᗮ) (W ℒ₂) hR.symm
                      ((Submission.FundBody.subCast (W₁ᗮ) (W ℒ₂) hR.symm).symm z)]
            _ = (z : E) := by
                    exact congrArg (fun w : ↥(W ℒ₂) => (w : E))
                      ((Submission.FundBody.subCast (W₁ᗮ) (W ℒ₂) hR.symm).apply_symm_apply z)
        change (v : E) ∈ VC (ℒ := ℒ₂)
        rw [hvE]
        exact hz
      · rfl
  have hq' : (f q : ↥(W ℒ₂)) ≠ 0 := by
    intro hz
    apply hq0
    have hval : (f q : E) = 0 := congrArg (fun z : ↥(W ℒ₂) => (z : E)) hz
    have hqval : (q : E) = 0 := by
      rw [← Submission.FundBody.subCast_apply (W₁ᗮ) (W ℒ₂) hR.symm q]
      exact hval
    exact Subtype.ext hqval
  have hq'mem : ((f q : ↥(W ℒ₂)) : E) ∈ ℒ₂ := by
    have hcast : ((f q : ↥(W ℒ₂)) : E) = (q : E) := by
      dsimp [f]
      exact Submission.FundBody.subCast_apply (W₁ᗮ) (W ℒ₂) hR.symm q
    rwa [hcast]
  have hmain := Submission.Intrinsic.inSpan_voronoi_disjoint_of_ambient_mem (ℒ := ℒ₂) (f q) hq' hq'mem
  -- hmain: Disjoint (interior {z : ↥(W ℒ₂) | (z : E) ∈ VC ℒ₂}) (((f q) +ᵥ {z | ...}))
  have hD' : Disjoint (interior D) ((((f q : ↥(W ℒ₂)) +ᵥ D))) := by
    dsimp [D]
    exact hmain
  exact disjoint_image_transport f (C := C) (D := D) hCD (a := q) (by
    dsimp [f]
    exact hD')


/-- Let `Q` be the orthogonal projection of `ℒ` onto the complement of the real span of `ℒ₁`.
Assume `ℒ₁` is primitive in `ℒ`, `Q` spans that complement, and `ℒ₁` and `Q` are orthogonal.
If `Q` and `ℒ₁ ⊔ Q` are discrete, the interior of `V(ℒ₁ ⊔ Q)` is disjoint from every
translate of that cell by a nonzero vector of `ℒ`. -/
theorem voronoi_interior_disjoint (ℒ₁ ℒ : Submodule ℤ E)
    (hΛd : DiscreteTopology ((ℒ₁ ⊔ (Submission.QuotientLattice.quotLattice ℒ (W ℒ₁))) : Submodule ℤ E))
    (hQd : DiscreteTopology ((Submission.QuotientLattice.quotLattice ℒ (W ℒ₁)) : Submodule ℤ E))
    (hp : ∀ x, x ∈ ℒ₁ ↔ x ∈ ℒ ∧ x ∈ W ℒ₁)
    (hop : Submission.QuotientLattice.OrthogonalPair ℒ₁ (Submission.QuotientLattice.quotLattice ℒ (W ℒ₁)))
    (hR : W (Submission.QuotientLattice.quotLattice ℒ (W ℒ₁)) = (W ℒ₁)ᗮ) :
    ∀ y : ℒ, y ≠ 0 → Disjoint
      (interior (VC (ℒ₁ ⊔ Submission.QuotientLattice.quotLattice ℒ (W ℒ₁))))
      (((y : E) +ᵥ (VC (ℒ₁ ⊔ Submission.QuotientLattice.quotLattice ℒ (W ℒ₁))))) := by
  classical
  let S : Submodule ℝ E := W ℒ₁
  let Q : Submodule ℤ E := Submission.QuotientLattice.quotLattice ℒ (W ℒ₁)
  intro y hy0
  rw [Set.disjoint_left]
  intro x hxI hxT
  let C₁ : Set (↥S) := {u : ↥S | (u : E) ∈ VC (ℒ := ℒ₁)}
  let C₂ : Set (↥(Sᗮ)) := {v : ↥(Sᗮ) | (v : E) ∈ VC (ℒ := Q)}
  have hKsum : VC (ℒ := (ℒ₁ ⊔ Q)) =
      {x : E | ∃ u ∈ C₁, ∃ v ∈ C₂, (u : E) + (v : E) = x} := by
    dsimp [C₁, C₂, S, Q]
    exact Submission.FundBody.voronoi_sup_eq_cell_sum ℒ₁ Q hop hR
  have hxI' : x ∈ interior {x : E | ∃ u ∈ C₁, ∃ v ∈ C₂, (u : E) + (v : E) = x} := by
    rw [← hKsum]
    exact hxI
  -- πx ∈ interior C₂ (the T-component of an interior point)
  have hπxI : (Submission.FundBody.phiOf_symmP S x).2 ∈ interior C₂ := by
    exact Submission.FundBody.interior_sum_component S C₁ C₂ hxI'
  -- x − y ∈ K
  have hxTr' : x - (y : E) ∈ VC (ℒ := (ℒ₁ ⊔ Q)) := by
    rcases (Set.mem_vadd_set.mp hxT) with ⟨k, hk, hxyk⟩
    have hkxy : k = x - (y : E) := by
      change (y : E) + k = x at hxyk
      simpa using (congrArg (fun z : E => z - (y : E)) hxyk)
    rwa [hkxy] at hk
  have hxTsum : x - (y : E) ∈ {x : E | ∃ u ∈ C₁, ∃ v ∈ C₂, (u : E) + (v : E) = x} := by
    rw [← hKsum]
    exact hxTr'
  -- π(x−y) = πx − πy ∈ C₂
  let πx : ↥(Sᗮ) := (Submission.FundBody.phiOf_symmP S x).2
  let πy : ↥(Sᗮ) := (Submission.FundBody.phiOf_symmP S (y : E)).2
  have hπxsub : πx - πy ∈ C₂ := by
    have hc := sum_component_mem S C₁ C₂ (x := x - (y : E)) hxTsum
    dsimp [πx, πy] at hc ⊢
    rwa [phiOf_symmP_component₂_sub S x (y : E)] at hc
  have hπxTr : πx ∈ (((πy : ↥(Sᗮ)) +ᵥ C₂)) := by
    rw [Set.mem_vadd_set]
    refine ⟨πx - πy, hπxsub, ?_⟩
    change πy + (πx - πy) = πx
    abel
  have hπxI' : πx ∈ interior C₂ := by
    simpa [πx] using hπxI
  -- πy ∈ Q
  have hπymem : ((πy : ↥(Sᗮ)) : E) ∈ Q := by
    dsimp [πy, S, Q]
    exact Submission.FundBody.phiOf_symmP_component_mem_quotLattice ℒ₁ ℒ y
  have hπy0 : πy = 0 := by
    by_contra hπyne
    have hdisj := compl_cell_disjoint_of_mem (ℒ₂ := Q) (W₁ := S) hR (q := πy) hπyne hπymem
    -- C₂ is the in-complement cell set of Q
    exact (Set.disjoint_left.mp hdisj) (by simpa [C₂] using hπxI') (by simpa [C₂, πy] using hπxTr)
  -- (y : E) ∈ S
  have hyS : (y : E) ∈ (S : Set E) := by
    have hdec : (y : E) = ((Submission.FundBody.phiOf_symmP S (y : E)).1 : E) +
        ((Submission.FundBody.phiOf_symmP S (y : E)).2 : E) := by
      have h := Submission.FundBody.phiOf_symmP_apply_symm S (y : E)
      -- h : (phiOf S (phiOf_symmP S (y:E)) : E) = (y : E)
      change ((Submission.FundBody.phiOf_symmP S (y : E)).1 : E) +
        ((Submission.FundBody.phiOf_symmP S (y : E)).2 : E) = (y : E) at h
      exact h.symm
    have hπyval : ((Submission.FundBody.phiOf_symmP S (y : E)).2 : E) = 0 := by
      have hv := congrArg (fun z : ↥(Sᗮ) => (z : E)) hπy0
      simpa using hv
    rw [hdec, hπyval, add_zero]
    exact (Submission.FundBody.phiOf_symmP S (y : E)).1.2
  -- primitive ⇒ (y : E) ∈ ℒ₁
  have hyL1 : (y : E) ∈ ℒ₁ := by
    exact (hp (y : E)).mpr ⟨y.2, by simpa [S] using hyS⟩
  -- y is a nonzero lattice point of Λ := ℒ₁ ⊔ Q
  let Λ : Submodule ℤ E := ℒ₁ ⊔ Q
  have hyΛ : (y : E) ∈ Λ := by
    dsimp [Λ]
    exact Submodule.mem_sup.mpr ⟨(y : E), hyL1, 0, Submodule.zero_mem Q, by simp⟩
  let z : Λ := ⟨(y : E), hyΛ⟩
  have hz0 : z ≠ 0 := by
    intro hzz
    apply hy0
    apply Subtype.ext
    exact congrArg (fun w : Λ => (w : E)) hzz
  haveI : DiscreteTopology Λ := by
    dsimp [Λ, Q]
    exact hΛd
  have h1 := Submission.Intrinsic.voronoi_interior_disjoint_ambient (n := m) (ℒ := Λ) z hz0
  have hxI'' : x ∈ interior (VC (ℒ := Λ)) := by
    dsimp [Λ]
    exact hxI
  have hxT'' : x ∈ (((z : E) +ᵥ (VC (ℒ := Λ)))) := by
    dsimp [z]
    exact hxT
  exact (Set.disjoint_left.mp h1) hxI'' hxT''

end

end Submission.Disjointness
