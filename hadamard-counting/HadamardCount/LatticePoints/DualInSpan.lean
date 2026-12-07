/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Submission.Transport
public import Submission.Poisson
import HadamardCount.LatticePoints.Sublattices
import Submission.RhoBasics
import Submission.MainStable

/-!
# The dual lattice inside the span

For a discrete lattice `ℒ` of any rank in `ℝⁿ`, `dualInSpan ℒ` is its dual lattice inside
its span, `{x ∈ span ℒ : ⟨x, y⟩ ∈ ℤ for all y ∈ ℒ}`. The file proves that it is discrete,
that it has the span and the rank of `ℒ`, that its determinant is `1/det ℒ`, and that its
dual is `ℒ`. The coarea identities give the determinant of a lattice in a subspace
in terms of its orthogonal lattice. The Gaussian mass also bounds the
number of points of a translate in a ball.
The counting proofs of Section 3 use these facts.
-/

public section

namespace HadamardCount.LatticePoints

open Module Real Matrix
open ReverseMinkowski
open Submission.QuotientLattice
open scoped Real BigOperators InnerProductSpace RealInnerProductSpace Pointwise

section DualInSpan

private lemma toSpanMap_realSpanIso_eq {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ]
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ realSpan ℒ) :
    Submission.Transport.toSpanMap ℒ (Submission.Transport.realSpanIso ℒ ⟨x, hx⟩) = x := by
  simp [Submission.Transport.toSpanMap]

private lemma toSpanMap_mem_realSpan {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ]
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℤ ℒ))) :
    Submission.Transport.toSpanMap ℒ w ∈ realSpan ℒ := by
  exact ((Submission.Transport.realSpanIso ℒ).symm w).2

/-- The dual lattice of `ℒ` inside its span, `{x ∈ span ℝ ℒ | ⟪x, y⟫_ℝ ∈ ℤ for all y ∈ ℒ}`,
for a discrete lattice `ℒ` of any rank `r` in `EuclideanSpace ℝ (Fin n)`. It is built by
transport to `EuclideanSpace ℝ (Fin r)`; `mem_dualInSpan_iff` gives the description. -/
noncomputable def dualInSpan {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ] :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  (Submission.Poisson.dual (Submission.Transport.transLattice ℒ)).map
    ((Submission.Transport.toSpanMap ℒ).restrictScalars ℤ)

/-- `x ∈ dualInSpan ℒ` if and only if `x` lies in the span of `ℒ` and `⟪x, y⟫_ℝ` is an
integer for every `y ∈ ℒ`. -/
theorem mem_dualInSpan_iff {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ]
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ dualInSpan ℒ ↔
      x ∈ realSpan ℒ ∧ ∀ y ∈ ℒ, ∃ z : ℤ, (z : ℝ) = ⟪x, y⟫_ℝ := by
  constructor
  · intro hx
    rcases Submodule.mem_map.mp hx with ⟨w, hw, rfl⟩
    refine ⟨toSpanMap_mem_realSpan ℒ w, ?_⟩
    intro y hy
    let y' : Submission.Transport.transLattice ℒ :=
      Submission.Transport.latticeEquiv ℒ ⟨y, hy⟩
    have hy_coe : Submission.Transport.toSpanMap ℒ (y' :
      EuclideanSpace ℝ (Fin (Module.finrank ℤ ℒ))) = y := by
      have hcoe := Submission.Transport.latticeEquiv_coe ℒ ⟨y, hy⟩
      change Submission.Transport.toSpanMap ℒ
          ((Submission.Transport.latticeEquiv ℒ ⟨y,
            hy⟩ : Submission.Transport.transLattice ℒ) :
            EuclideanSpace ℝ (Fin (Module.finrank ℤ ℒ))) = y
      rw [hcoe]
      exact toSpanMap_realSpanIso_eq ℒ (mem_realSpan hy)
    rcases (Submission.Poisson.mem_dual.mp hw) y' with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [hz, ← hy_coe]
    exact (Submission.Transport.toSpanMap_inner ℒ w (y' :
      EuclideanSpace ℝ (Fin (Module.finrank ℤ ℒ)))).symm
  · rintro ⟨hxSpan, hxInt⟩
    let w := Submission.Transport.realSpanIso ℒ ⟨x, hxSpan⟩
    refine Submodule.mem_map.mpr ⟨w, ?_, toSpanMap_realSpanIso_eq ℒ hxSpan⟩
    rw [Submission.Poisson.mem_dual]
    intro y'
    have hy : Submission.Transport.toSpanMap ℒ (y' :
      EuclideanSpace ℝ (Fin (Module.finrank ℤ ℒ))) ∈ ℒ :=
      Submission.Transport.toSpanMap_mem_lattice ℒ y'.2
    rcases hxInt _ hy with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [hz, ← toSpanMap_realSpanIso_eq ℒ hxSpan]
    exact Submission.Transport.toSpanMap_inner ℒ w (y' :
      EuclideanSpace ℝ (Fin (Module.finrank ℤ ℒ)))

/-- `dualInSpan ℒ` is discrete. -/
scoped instance dualInSpan_discrete {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ] :
    DiscreteTopology (dualInSpan ℒ) := by
  classical
  let T := Submission.Transport.transLattice ℒ
  have : DiscreteTopology T := Submission.Transport.transLattice_discrete ℒ
  have hT_zl : IsZLattice ℝ T :=
    Submission.MainStable.isZLattice_of_finrank T (Submission.Transport.finrank_transLattice ℒ)
  have : DiscreteTopology (Submission.Poisson.dual T) :=
    Submission.Poisson.dual_discreteTopology_of_zlattice hT_zl
  rcases Submission.Transport.norm_gap_of_discrete (Submission.Poisson.dual T) with ⟨ε,
    hε, hgap⟩
  apply Submission.Transport.discrete_of_norm_gap
  refine ⟨ε, hε, ?_⟩
  intro g hg0
  rcases Submodule.mem_map.mp g.2 with ⟨w, hw, hwg⟩
  have hw0 : (⟨w, hw⟩ : Submission.Poisson.dual T) ≠ 0 := by
    intro h0
    apply hg0
    apply Subtype.ext
    have hwz : w = 0 := congrArg Subtype.val h0
    have hgx : (g : EuclideanSpace ℝ (Fin n)) = 0 := by
      simpa [hwz] using hwg.symm
    exact hgx
  have hnorm_w : ε ≤ ‖w‖ := hgap ⟨w, hw⟩ hw0
  have hnorm_g : ‖(g : EuclideanSpace ℝ (Fin n))‖ = ‖w‖ := by
    have hwg' : (Submission.Transport.toSpanMap ℒ) w = (g : EuclideanSpace ℝ (Fin n)) := hwg
    rw [← hwg', norm_toSpanMap]
  linarith

/-- `dualInSpan ℒ` has the same real span as `ℒ`. -/
theorem realSpan_dualInSpan {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ] :
    realSpan (dualInSpan ℒ) = realSpan ℒ := by
  classical
  let T := Submission.Transport.transLattice ℒ
  have : DiscreteTopology T := Submission.Transport.transLattice_discrete ℒ
  have hT_zl : IsZLattice ℝ T :=
    Submission.MainStable.isZLattice_of_finrank T (Submission.Transport.finrank_transLattice ℒ)
  apply le_antisymm
  · rw [realSpan, Submodule.span_le]
    intro x hx
    exact ((mem_dualInSpan_iff ℒ x).1 hx).1
  · intro x hx
    let w := Submission.Transport.realSpanIso ℒ ⟨x, hx⟩
    have hw_top : w ∈ Submodule.span ℝ ((Submission.Poisson.dual T : Submodule ℤ _) :
      Set _) := by
      rw [Submission.Poisson.dual_span_eq_top hT_zl]
      trivial
    have hmap : Submission.Transport.toSpanMap ℒ w ∈
        (Submodule.span ℝ ((Submission.Poisson.dual T : Submodule ℤ _) : Set _)).map
          (Submission.Transport.toSpanMap ℒ) :=
      Submodule.mem_map_of_mem hw_top
    rw [Submodule.map_span] at hmap
    have himg : Submission.Transport.toSpanMap ℒ ''
        ((Submission.Poisson.dual T : Submodule ℤ _) : Set _) =
        ((dualInSpan ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : Set _) := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact Submodule.mem_map.mpr ⟨u, hu, rfl⟩
      · intro hy
        rcases Submodule.mem_map.mp hy with ⟨u, hu, rfl⟩
        exact ⟨u, hu, rfl⟩
    rw [himg, toSpanMap_realSpanIso_eq ℒ hx] at hmap
    exact hmap

/-- `dualInSpan ℒ` has the same `ℤ`-rank as `ℒ`. -/
theorem finrank_dualInSpan {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ] :
    Module.finrank ℤ (dualInSpan ℒ) = Module.finrank ℤ ℒ := by
  have h1 := Commons.Lattice.Discrete.finrank_span_eq_finrank n (dualInSpan ℒ)
  have h2 := Commons.Lattice.Discrete.finrank_span_eq_finrank n ℒ
  have hspan : Submodule.span ℝ ((dualInSpan ℒ :
    Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) =
      Submodule.span ℝ ((ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) :=
    realSpan_dualInSpan ℒ
  calc
    Module.finrank ℤ (dualInSpan ℒ)
        = Module.finrank ℝ (Submodule.span ℝ
            ((dualInSpan ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
              Set (EuclideanSpace ℝ (Fin n)))) := h1.symm
    _ = Module.finrank ℝ (Submodule.span ℝ
            ((ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
              Set (EuclideanSpace ℝ (Fin n)))) :=
          LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hspan)
    _ = Module.finrank ℤ ℒ := h2

/-- The isometry `toSpanMap ℒ` from `EuclideanSpace ℝ (Fin (finrank ℤ ℒ))` onto the span of
`ℒ` preserves the determinant of every discrete lattice. -/
theorem det_map_toSpanMap {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ]
    (N : Submodule ℤ (EuclideanSpace ℝ (Fin (Module.finrank ℤ ℒ)))) [DiscreteTopology N]
    [DiscreteTopology (N.map ((Submission.Transport.toSpanMap ℒ).restrictScalars ℤ))] :
    determinant (N.map ((Submission.Transport.toSpanMap ℒ).restrictScalars ℤ)) =
      determinant N := by
  have hd : DiscreteTopology (Submission.Transport.pullback ℒ N) := by
    rw [Submission.Transport.pullback_eq_map]
    infer_instance
  simpa only [Submission.Transport.pullback_eq_map] using Submission.Transport.det_pullback ℒ N

private lemma det_poisson_dual {r : ℕ}
    (T : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology T] (hT : IsZLattice ℝ T)
    [DiscreteTopology (Submission.Poisson.dual T)] :
    determinant (Submission.Poisson.dual T) = 1 / determinant T := by
  have h1 := Submission.Poisson.rho_gamma_psf hT 1 one_pos
  have hdualZ : IsZLattice ℝ (Submission.Poisson.dual T) :=
    Submission.Poisson.dual_isZLattice_of_zlattice hT
  have : DiscreteTopology (Submission.Poisson.dual (Submission.Poisson.dual T)) := by
    rw [Submission.Poisson.dual_dual_eq_self hT]
    infer_instance
  have h2 := Submission.Poisson.rho_gamma_psf hdualZ 1 one_pos
  have hdd : ρ (1 / 1)
    (Submission.Poisson.dual (Submission.Poisson.dual T)) =
      ρ 1 T := by
    rw [one_div_one, Submission.Poisson.dual_dual_eq_self hT]
  rw [one_pow, one_mul, hdd] at h2
  rw [one_pow, one_mul, one_div_one] at h1
  have hmul : ρ 1 T * (determinant T * determinant
    (Submission.Poisson.dual T)) =
      ρ 1 T := by
    calc
      ρ 1 T * (determinant T * determinant (Submission.Poisson.dual T))
          = (ρ 1 T * determinant T) * determinant (Submission.Poisson.dual
            T) := by ring
      _ = ρ 1 (Submission.Poisson.dual T) * determinant
        (Submission.Poisson.dual T) := by
            rw [h1]
      _ = ρ 1 T := h2
  have hrho_pos : ρ 1 T ≠ 0 := by
    have hge : 1 ≤ ρ 1 T := Submission.RhoBasics.rho_ge_one T one_ne_zero
    linarith
  have hprod : determinant T * determinant (Submission.Poisson.dual T) = 1 := by
    have := mul_left_cancel₀ hrho_pos (hmul.trans (mul_one _).symm)
    exact this
  exact eq_one_div_of_mul_eq_one_right hprod

/-- `det (dualInSpan ℒ) = 1 / det ℒ`. -/
theorem det_dualInSpan {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ] :
    determinant (dualInSpan ℒ) = 1 / determinant ℒ := by
  let T := Submission.Transport.transLattice ℒ
  have : DiscreteTopology T := Submission.Transport.transLattice_discrete ℒ
  have hT : IsZLattice ℝ T :=
    Submission.MainStable.isZLattice_of_finrank T (Submission.Transport.finrank_transLattice ℒ)
  have : DiscreteTopology (Submission.Poisson.dual T) :=
    Submission.Poisson.dual_discreteTopology_of_zlattice hT
  have : DiscreteTopology ((Submission.Poisson.dual T).map
      ((Submission.Transport.toSpanMap ℒ).restrictScalars ℤ)) :=
    dualInSpan_discrete ℒ
  calc
    determinant (dualInSpan ℒ)
        = determinant ((Submission.Poisson.dual T).map
            ((Submission.Transport.toSpanMap ℒ).restrictScalars ℤ)) := rfl
    _ = determinant (Submission.Poisson.dual T) := det_map_toSpanMap ℒ (Submission.Poisson.dual T)
    _ = 1 / determinant T := det_poisson_dual T hT
    _ = 1 / determinant ℒ := by rw [Submission.Transport.det_transported ℒ]

/-- `dualInSpan (dualInSpan ℒ) = ℒ`. -/
theorem dualInSpan_involutive {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ] :
    dualInSpan (dualInSpan ℒ) = ℒ := by
  classical
  let T := Submission.Transport.transLattice ℒ
  have : DiscreteTopology T := Submission.Transport.transLattice_discrete ℒ
  have hT : IsZLattice ℝ T :=
    Submission.MainStable.isZLattice_of_finrank T (Submission.Transport.finrank_transLattice ℒ)
  ext x
  constructor
  · intro hx
    rcases (mem_dualInSpan_iff (dualInSpan ℒ) x).1 hx with ⟨hxSpan, hxInt⟩
    rw [realSpan_dualInSpan ℒ] at hxSpan
    let u := Submission.Transport.realSpanIso ℒ ⟨x, hxSpan⟩
    have hu_mem : u ∈ Submission.Poisson.dual (Submission.Poisson.dual T) := by
      rw [Submission.Poisson.mem_dual]
      intro v
      have hv_dual : Submission.Transport.toSpanMap ℒ (v :
        EuclideanSpace ℝ (Fin (Module.finrank ℤ ℒ))) ∈
          dualInSpan ℒ := Submodule.mem_map.mpr ⟨v, v.2, rfl⟩
      rcases hxInt _ hv_dual with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      rw [hz, ← toSpanMap_realSpanIso_eq ℒ hxSpan]
      exact Submission.Transport.toSpanMap_inner ℒ u _
    rw [Submission.Poisson.dual_dual_eq_self hT] at hu_mem
    have hmem := Submission.Transport.toSpanMap_mem_lattice ℒ hu_mem
    rwa [toSpanMap_realSpanIso_eq ℒ hxSpan] at hmem
  · intro hx
    refine (mem_dualInSpan_iff (dualInSpan ℒ) x).2 ⟨?_, ?_⟩
    · rw [realSpan_dualInSpan ℒ]
      exact mem_realSpan hx
    · intro w hw
      rcases (mem_dualInSpan_iff ℒ w).1 hw with ⟨_, hwInt⟩
      rcases hwInt x hx with ⟨z, hz⟩
      exact ⟨z, by rw [real_inner_comm]; exact hz⟩

private lemma inner_innerDualBasis_eq {r : ℕ}
    (β_star : Basis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))) (i j : Fin r) :
    ⟪Submission.Poisson.innerDualBasis β_star i, β_star j⟫_ℝ = if j = i then 1 else 0 := by
  exact LinearMap.BilinForm.apply_dualBasis_left Submission.Poisson.innerBilin_nondegenerate β_star
    i j

private lemma repr_innerDualBasis_eq {r : ℕ}
    (β_star : Basis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)))
    (x : EuclideanSpace ℝ (Fin r)) (k : Fin r) :
    (Submission.Poisson.innerDualBasis β_star).repr x k = ⟪x, β_star k⟫_ℝ := by
  exact LinearMap.BilinForm.dualBasis_repr_apply Submission.Poisson.innerBilin_nondegenerate β_star
    x k

/-- Intersecting a lattice with a real subspace gives a primitive sublattice. -/
theorem primitive_inter_real_subspace {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Primitive (L ⊓ S.restrictScalars ℤ) L := by
  intro x
  constructor
  · intro hx
    exact ⟨hx.1, mem_realSpan hx⟩
  · rintro ⟨hxL, hxSpan⟩
    have hspan : realSpan (L ⊓ S.restrictScalars ℤ) ≤ S :=
      Submodule.span_le.mpr (fun _ hy => hy.2)
    exact ⟨hxL, hspan hxSpan⟩

private lemma dual_coarea_fullrank {r : ℕ}
    (T : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology T] (hT : IsZLattice ℝ T)
    (M' : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology M']
    (hp : Primitive M' (Submission.Poisson.dual T)) :
    let K' : Submodule ℤ (EuclideanSpace ℝ (Fin r)) :=
      T ⊓ (realSpan M')ᗮ.restrictScalars ℤ
    have : DiscreteTopology K' :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := r) (ℒ := T) (ℒ' := K') inf_le_left
    Primitive K' T ∧
    Module.finrank ℤ M' + Module.finrank ℤ K' = Module.finrank ℤ T ∧
    determinant M' = determinant K' / determinant T := by
  classical
  let E' := EuclideanSpace ℝ (Fin r)
  let K' : Submodule ℤ E' := T ⊓ (realSpan M')ᗮ.restrictScalars ℤ
  have : DiscreteTopology K' :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := r) (ℒ := T) (ℒ' := K') inf_le_left
  have : DiscreteTopology (Submission.Poisson.dual T) :=
    Submission.Poisson.dual_discreteTopology_of_zlattice hT
  have hdualZ : IsZLattice ℝ (Submission.Poisson.dual T) :=
    Submission.Poisson.dual_isZLattice_of_zlattice hT
  have hfin_T : Module.finrank ℤ T = r := by
    have : IsZLattice ℝ T := hT
    rw [ZLattice.rank ℝ T]
    simp
  have hfin_dual : Module.finrank ℤ (Submission.Poisson.dual T) = r := by
    have : IsZLattice ℝ (Submission.Poisson.dual T) := hdualZ
    rw [ZLattice.rank ℝ (Submission.Poisson.dual T)]
    simp
  rcases Submission.SubLattice.adapted_basis (ℒ' := M') (ℒ := Submission.Poisson.dual T) hp with
    ⟨hd0, e_star0, he_star0⟩
  let d := Module.finrank ℤ M'
  have hd : d ≤ r := by
    dsimp [d]
    omega
  let ρIdx : Fin (Module.finrank ℤ (Submission.Poisson.dual T)) ≃ Fin r := finCongr hfin_dual
  let e_star : Basis (Fin r) ℤ (Submission.Poisson.dual T) := e_star0.reindex ρIdx
  have he_star : ∀ i : Fin d,
      ((e_star (Fin.castLE hd i) : Submission.Poisson.dual T) : E') =
        ((Module.finBasis ℤ M' i : M') : E') := by
    intro i
    dsimp [e_star]
    rw [Basis.reindex_apply]
    have hidx : ρIdx.symm (Fin.castLE hd i) = Fin.castLE hd0 i := by
      ext
      simp [ρIdx]
    rw [hidx]
    exact he_star0 i
  have : IsZLattice ℝ (Submission.Poisson.dual T) := hdualZ
  let β_star : Basis (Fin r) ℝ E' := e_star.ofZLatticeBasis ℝ
  have hβ_star_val : ∀ k : Fin r,
      β_star k = ((e_star k : Submission.Poisson.dual T) : E') := by
    intro k
    dsimp [β_star]
    simp [Basis.ofZLatticeBasis]
  let β : Basis (Fin r) ℝ E' := Submission.Poisson.innerDualBasis β_star
  have hT_span : T = Submodule.span ℤ (Set.range β) := by
    have h1 : Submission.Poisson.dual (Submission.Poisson.dual T) = T :=
      Submission.Poisson.dual_dual_eq_self hT
    have h2 : Submodule.span ℤ (Set.range β_star) = Submission.Poisson.dual T :=
      e_star.ofZLatticeBasis_span ℝ
    have h3 := Submission.Poisson.dual_eq_span_dualBasis (Submission.Poisson.dual T) β_star h2
    rw [h1] at h3
    exact h3
  let tail : Fin (r - d) → E' := fun j => β (Submission.QuotientLattice.tailEmb (n := r) hd j)
  have hM'_span : realSpan M' = Submodule.span ℝ (Set.range (fun i : Fin d =>
      ((Module.finBasis ℤ M' i : M') : E'))) := by
    have : Module.Free ℤ M' := instModuleFree_of_discrete_submodule M'
    have : Module.Finite ℤ M' := instModuleFinite_of_discrete_submodule M'
    exact Submission.QuotientLattice.realSpan_eq_span_basis (ℒ := M')
  have hK'_eq : K' = Submodule.span ℤ (Set.range tail) := by
    apply le_antisymm
    · intro x hx
      have hxT : x ∈ Submodule.span ℤ (Set.range β) := hT_span ▸ hx.1
      rcases (Submodule.mem_span_range_iff_exists_fun (R := ℤ)).1 hxT with ⟨c, hc⟩
      have hcoord : ∀ k : Fin r, (c k : ℝ) = ⟪x, β_star k⟫_ℝ := by
        intro k
        have hxR : x = ∑ j : Fin r, (c j : ℝ) • β j := by
          rw [← hc]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          exact (Int.cast_smul_eq_zsmul ℝ (c j) (β j)).symm
        have hrepr : β.repr x k = (c k : ℝ) := by
          rw [hxR, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
          simp [Basis.repr_self, Finsupp.single_apply]
        rw [← hrepr]
        exact repr_innerDualBasis_eq β_star x k
      have hc_head : ∀ i : Fin d, c (Fin.castLE hd i) = 0 := by
        intro i
        have hmem_M' : β_star (Fin.castLE hd i) ∈ realSpan M' := by
          rw [hβ_star_val, he_star i]
          exact mem_realSpan (Module.finBasis ℤ M' i).2
        have horth := (Submodule.mem_orthogonal (realSpan M') x).1 hx.2 (β_star (Fin.castLE hd i))
          hmem_M'
        have hr0 : (c (Fin.castLE hd i) : ℝ) = 0 := by
          rw [hcoord, real_inner_comm]
          exact horth
        exact Int.cast_eq_zero.mp hr0
      refine (Submodule.mem_span_range_iff_exists_fun (R := ℤ)).2
        ⟨fun j => c (Submission.QuotientLattice.tailEmb (n := r) hd j), ?_⟩
      rw [← hc]
      let φ : Fin d ⊕ Fin (r - d) ≃ Fin r :=
        Commons.Lattice.Module.BasisExtensionPure.blockEquiv hd
      have hsplit1 : (∑ j : Fin (r - d), c (Submission.QuotientLattice.tailEmb (n :=
        r) hd j) • tail j) =
          ∑ j : Fin (r - d), c (φ (Sum.inr j)) • β (φ (Sum.inr j)) := rfl
      have hsplit2 : (∑ k : Fin r, c k • β k) =
          (∑ i : Fin d, c (φ (Sum.inl i)) • β (φ (Sum.inl i))) +
            ∑ j : Fin (r - d), c (φ (Sum.inr j)) • β (φ (Sum.inr j)) := by
        rw [← Fintype.sum_equiv φ _ (fun k => c k • β k) (fun _ => rfl), Fintype.sum_sum_type]
      have hhead_zero : (∑ i : Fin d, c (φ (Sum.inl i)) • β (φ (Sum.inl i))) = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have hφ : φ (Sum.inl i) = Fin.castLE hd i := rfl
        rw [hφ, hc_head i, zero_smul]
      rw [hsplit1, hsplit2, hhead_zero, zero_add]
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hT_span]
        exact Submodule.subset_span ⟨Submission.QuotientLattice.tailEmb (n := r) hd j, rfl⟩
      · change tail j ∈ (realSpan M')ᗮ
        rw [Submodule.mem_orthogonal]
        intro y hy
        rw [hM'_span] at hy
        rcases (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).1 hy with ⟨a, rfl⟩
        rw [sum_inner]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [real_inner_smul_left]
        have hne : Fin.castLE hd i ≠ Submission.QuotientLattice.tailEmb (n := r) hd j := by
          intro hEq
          have hval := congrArg Fin.val hEq
          simp [Submission.QuotientLattice.tailEmb] at hval
          omega
        have hin : ⟪β_star (Fin.castLE hd i),
            β (Submission.QuotientLattice.tailEmb (n := r) hd j)⟫_ℝ = 0 := by
          rw [real_inner_comm]
          have := inner_innerDualBasis_eq β_star (Submission.QuotientLattice.tailEmb (n :=
            r) hd j) (Fin.castLE hd i)
          simpa [hne] using this
        rw [← he_star i, ← hβ_star_val, hin, mul_zero]
  have hli_tail : LinearIndependent ℝ tail := by
    refine β.linearIndependent.comp (Submission.QuotientLattice.tailEmb (n := r) hd) ?_
    intro j₁ j₂ hEq
    exact Fin.ext (by
      have hv := congrArg Fin.val hEq
      simp [Submission.QuotientLattice.tailEmb] at hv
      omega)
  have hfin_K' : Module.finrank ℤ K' = r - d := by
    have hliZ : LinearIndependent ℤ tail := hli_tail.restrict_scalars' ℤ
    rcases Submission.Uncrossing.basis_of_ambient (M := K') (w := tail) (le_of_eq hK'_eq)
      (fun j => hK'_eq ▸ Submodule.subset_span ⟨j, rfl⟩) hliZ with ⟨βK', _⟩
    simpa using Module.finrank_eq_card_basis βK'
  have hrealSpan_K' : realSpan K' = (realSpan M')ᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [realSpan, Submodule.span_le]
      intro x hx
      exact hx.2
    · have h1 := Commons.Lattice.Discrete.finrank_span_eq_finrank r K'
      have h2 := Commons.Lattice.Discrete.finrank_span_eq_finrank r M'
      have h3 : Module.finrank ℝ (realSpan M') + Module.finrank ℝ (realSpan M')ᗮ = r := by
        simpa [E'] using Submodule.finrank_add_finrank_orthogonal (realSpan M')
      change Module.finrank ℝ (Submodule.span ℝ (K' : Set (EuclideanSpace ℝ (Fin r)))) =
        Module.finrank ℝ (realSpan M')ᗮ
      rw [h1, hfin_K']
      change Module.finrank ℝ (realSpan M') = Module.finrank ℤ M' at h2
      omega
  have hprim_K' : Primitive K' T := primitive_inter_real_subspace T (realSpan M')ᗮ
  let S := realSpan K'
  let Q := quotLattice T S
  have : DiscreteTopology Q :=
    Commons.Lattice.Discrete.discreteTopology_quotLattice (ℒ' := K') (ℒ := T) S rfl hprim_K'
  have hq_det : determinant Q = determinant T / determinant K' :=
    Submission.SubLattice.determinant_quot_generic (nA := r) (ℒ' := K') (ℒ := T) S rfl hprim_K'
  have hS_orth : Sᗮ = realSpan M' := by
    dsimp [S]
    rw [hrealSpan_K', Submodule.orthogonal_orthogonal]
  have hQ_eq : Q = T.map (((realSpan M').starProjection : E' →ₗ[ℝ] E').restrictScalars ℤ) :=
    by
    have hproj : ∀ y : E', Sᗮ.starProjection y = (realSpan M').starProjection y := by
      intro y
      have h1 : Sᗮ.starProjection y ∈ realSpan M' :=
        hS_orth ▸ Submodule.starProjection_apply_mem Sᗮ y
      have h2 : y - Sᗮ.starProjection y ∈ (realSpan M')ᗮ := by
        rw [← hS_orth]
        exact Submodule.sub_starProjection_mem_orthogonal y
      have h3 : (realSpan M').starProjection (Sᗮ.starProjection y) = Sᗮ.starProjection y :=
        Submodule.starProjection_eq_self_iff.mpr h1
      have h4 : (realSpan M').starProjection (y - Sᗮ.starProjection y) = 0 := by
        have hmem : (realSpan M').starProjection (y - Sᗮ.starProjection y) ∈ realSpan M' :=
          Submodule.starProjection_apply_mem (realSpan M') _
        have horth : (realSpan M').starProjection (y - Sᗮ.starProjection y) ∈
          (realSpan M')ᗮ := by
          have hsub : (y - Sᗮ.starProjection y) -
              (realSpan M').starProjection (y - Sᗮ.starProjection y) ∈ (realSpan M')ᗮ :=
            Submodule.sub_starProjection_mem_orthogonal _
          have hdiff := (realSpan M')ᗮ.sub_mem h2 hsub
          simpa [sub_sub_cancel] using hdiff
        rw [← inner_self_eq_zero (𝕜 := ℝ)]
        exact (Submodule.mem_orthogonal _ _).1 horth _ hmem
      calc
        Sᗮ.starProjection y = (realSpan M').starProjection (Sᗮ.starProjection y) +
            (realSpan M').starProjection (y - Sᗮ.starProjection y) := by rw [h3, h4, add_zero]
        _ = (realSpan M').starProjection (Sᗮ.starProjection y + (y - Sᗮ.starProjection y)) := by
            rw [← map_add]
        _ = (realSpan M').starProjection y := by rw [add_sub_cancel]
    ext x
    simp only [Q, quotLattice, Submodule.mem_map, LinearMap.coe_restrictScalars,
      ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (hproj y).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, hproj y⟩
  have hrealSpan_Q : realSpan Q = realSpan M' := by
    apply le_antisymm
    · rw [realSpan, Submodule.span_le]
      intro x hx
      rw [hQ_eq] at hx
      rcases Submodule.mem_map.mp hx with ⟨y, _, rfl⟩
      exact Submodule.starProjection_apply_mem (realSpan M') y
    · intro x hx
      have hx_top : x ∈ Submodule.span ℝ (T : Set E') := by
        rw [hT.span_top]
        trivial
      have hmap : ((realSpan M').starProjection : E' →ₗ[ℝ] E') x ∈
          (Submodule.span ℝ (T : Set E')).map ((realSpan M').starProjection :
            E' →ₗ[ℝ] E') :=
        Submodule.mem_map_of_mem hx_top
      rw [Submodule.map_span] at hmap
      have himg : ((realSpan M').starProjection : E' →ₗ[ℝ] E') '' (T : Set E') =
        (Q : Set E') := by
        ext y
        rw [hQ_eq]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact Submodule.mem_map.mpr ⟨u, hu, rfl⟩
        · intro hy
          rcases Submodule.mem_map.mp hy with ⟨u, hu, rfl⟩
          exact ⟨u, hu, rfl⟩
      rw [himg] at hmap
      change (realSpan M').starProjection x ∈ Submodule.span ℝ (Q : Set E') at hmap
      rw [Submodule.starProjection_eq_self_iff.mpr hx] at hmap
      exact hmap
  have hdual_Q : dualInSpan Q = M' := by
    ext w
    constructor
    · intro hw
      rcases (mem_dualInSpan_iff Q w).1 hw with ⟨hwSpan, hwInt⟩
      rw [hrealSpan_Q] at hwSpan
      have hw_dualT : w ∈ Submission.Poisson.dual T := by
        rw [Submission.Poisson.mem_dual]
        intro y
        let q : E' := (realSpan M').starProjection (y : E')
        have hqQ : q ∈ Q := by
          rw [hQ_eq]
          exact Submodule.mem_map.mpr ⟨y, y.2, rfl⟩
        rcases hwInt q hqQ with ⟨z, hz⟩
        refine ⟨z, ?_⟩
        have hdecomp := proj_decomp (realSpan M') (y : E')
        have horth : ⟪w, (realSpan M')ᗮ.starProjection (y : E')⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal (realSpan M') _).mp
            (Submodule.starProjection_apply_mem (realSpan M')ᗮ (y : E')) w hwSpan
        have hinner_eq : ⟪w, (y : E')⟫_ℝ = ⟪w, q⟫_ℝ := by
          calc
            ⟪w, (y : E')⟫_ℝ
                = ⟪w, q + (realSpan M')ᗮ.starProjection (y : E')⟫_ℝ := by
                  conv_lhs => rw [hdecomp]
            _ = ⟪w, q⟫_ℝ + ⟪w, (realSpan M')ᗮ.starProjection (y : E')⟫_ℝ :=
              inner_add_right _ _ _
            _ = ⟪w, q⟫_ℝ := by rw [horth, add_zero]
        rw [hinner_eq]
        exact hz
      exact (hp w).mpr ⟨hw_dualT, hwSpan⟩
    · intro hw
      refine (mem_dualInSpan_iff Q w).2 ⟨?_, ?_⟩
      · rw [hrealSpan_Q]
        exact mem_realSpan hw
      · intro q hq
        rw [hQ_eq] at hq
        rcases Submodule.mem_map.mp hq with ⟨y, hy, rfl⟩
        have hw_dualT : w ∈ Submission.Poisson.dual T := (hp w).mp hw |>.1
        rcases (Submission.Poisson.mem_dual.mp hw_dualT) ⟨y, hy⟩ with ⟨z, hz⟩
        refine ⟨z, ?_⟩
        have hwSpan : w ∈ realSpan M' := mem_realSpan hw
        have horth : ⟪w, (realSpan M')ᗮ.starProjection y⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal (realSpan M') _).mp
            (Submodule.starProjection_apply_mem (realSpan M')ᗮ y) w hwSpan
        have hdecomp := proj_decomp (realSpan M') y
        have hinner_eq : ⟪w, (realSpan M').starProjection y⟫_ℝ = ⟪w, y⟫_ℝ := by
          calc
            ⟪w, (realSpan M').starProjection y⟫_ℝ
                = ⟪w, (realSpan M').starProjection y⟫_ℝ +
                    ⟪w, (realSpan M')ᗮ.starProjection y⟫_ℝ := by rw [horth, add_zero]
            _ = ⟪w, (realSpan M').starProjection y + (realSpan M')ᗮ.starProjection y⟫_ℝ :=
                  (inner_add_right _ _ _).symm
            _ = ⟪w, y⟫_ℝ := by rw [← hdecomp]
        dsimp only [LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe]
        rw [hinner_eq]
        exact hz
  have hdet_Q_inv : determinant Q = 1 / determinant M' := by
    have h1 := det_dualInSpan Q
    have h2 : determinant (dualInSpan Q) = determinant M' :=
      Submission.Uncrossing.det_eq_of_eq hdual_Q
    rw [h2] at h1
    have hQpos : determinant Q ≠ 0 := (Submission.Uncrossing.det_pos (L := Q)).ne'
    have hM'pos : determinant M' ≠ 0 := (Submission.Uncrossing.det_pos (L := M')).ne'
    field_simp [hQpos, hM'pos] at h1 ⊢
    linarith
  have hdet_eq : determinant M' = determinant K' / determinant T := by
    have hK'pos : determinant K' ≠ 0 := (Submission.Uncrossing.det_pos (L := K')).ne'
    have hTpos : determinant T ≠ 0 := (Submission.Uncrossing.det_pos (L := T)).ne'
    have hM'pos : determinant M' ≠ 0 := (Submission.Uncrossing.det_pos (L := M')).ne'
    rw [hdet_Q_inv] at hq_det
    field_simp [hK'pos, hTpos, hM'pos] at hq_det ⊢
    linarith
  refine ⟨hprim_K', ?_, hdet_eq⟩
  rw [hfin_K', hfin_T]
  dsimp [d]
  omega

/-- Let `M` be the intersection of `dualInSpan ℒ` with the span of `M`, and let
`K = ℒ ∩ (span ℝ M)⊥`. Then `K` is primitive in `ℒ`, `rank M + rank K = rank ℒ`, and
`det M = det K / det ℒ`. -/
theorem dual_coarea_det {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ]
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology M]
    (hp : Primitive M (dualInSpan ℒ)) :
    let K : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
      ℒ ⊓ (realSpan M)ᗮ.restrictScalars ℤ
    have : DiscreteTopology K :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ℒ) (ℒ' := K) inf_le_left
    Primitive K ℒ ∧
    Module.finrank ℤ M + Module.finrank ℤ K = Module.finrank ℤ ℒ ∧
    determinant M = determinant K / determinant ℒ := by
  classical
  let K : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
    ℒ ⊓ (realSpan M)ᗮ.restrictScalars ℤ
  have : DiscreteTopology K :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ℒ) (ℒ' := K) inf_le_left
  let T := Submission.Transport.transLattice ℒ
  have : DiscreteTopology T := Submission.Transport.transLattice_discrete ℒ
  have hT : IsZLattice ℝ T :=
    Submission.MainStable.isZLattice_of_finrank T (Submission.Transport.finrank_transLattice ℒ)
  let M' : Submodule ℤ (EuclideanSpace ℝ (Fin (Module.finrank ℤ ℒ))) :=
    M.comap ((Submission.Transport.toSpanMap ℒ).restrictScalars ℤ)
  have hM_le_dual : M ≤ dualInSpan ℒ := Primitive.le hp
  have hM'_map : M'.map ((Submission.Transport.toSpanMap ℒ).restrictScalars ℤ) = M := by
    apply le_antisymm
    · intro x hx
      rcases Submodule.mem_map.mp hx with ⟨w, hw, rfl⟩
      exact hw
    · intro x hx
      have hxSpan : x ∈ realSpan ℒ := ((mem_dualInSpan_iff ℒ x).1 (hM_le_dual hx)).1
      refine Submodule.mem_map.mpr ⟨Submission.Transport.realSpanIso ℒ ⟨x, hxSpan⟩, ?_,
        toSpanMap_realSpanIso_eq ℒ hxSpan⟩
      change Submission.Transport.toSpanMap ℒ (Submission.Transport.realSpanIso ℒ ⟨x,
        hxSpan⟩) ∈ M
      rwa [toSpanMap_realSpanIso_eq ℒ hxSpan]
  have hM'_le : M' ≤ Submission.Poisson.dual T := by
    intro w hw
    have hwM : Submission.Transport.toSpanMap ℒ w ∈ M := hw
    have hw_dual : Submission.Transport.toSpanMap ℒ w ∈ dualInSpan ℒ := hM_le_dual hwM
    rw [Submission.Poisson.mem_dual]
    intro y'
    have hy : Submission.Transport.toSpanMap ℒ (y' :
      EuclideanSpace ℝ (Fin (Module.finrank ℤ ℒ))) ∈ ℒ :=
      Submission.Transport.toSpanMap_mem_lattice ℒ y'.2
    rcases ((mem_dualInSpan_iff ℒ _).1 hw_dual).2 _ hy with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [hz]
    exact Submission.Transport.toSpanMap_inner ℒ w _
  have : DiscreteTopology (Submission.Poisson.dual T) :=
    Submission.Poisson.dual_discreteTopology_of_zlattice hT
  have : DiscreteTopology M' :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := Module.finrank ℤ ℒ)
      (ℒ := Submission.Poisson.dual T) (ℒ' := M') hM'_le
  have hrealSpan_M : realSpan M = (realSpan M').map (Submission.Transport.toSpanMap ℒ) := by
    rw [← hM'_map, realSpan, realSpan, Submodule.map_span, Submodule.map_coe]
    rfl
  have hp' : Primitive M' (Submission.Poisson.dual T) := by
    intro w
    constructor
    · intro hw
      exact ⟨hM'_le hw, mem_realSpan hw⟩
    · rintro ⟨hw_dual, hwSpan⟩
      change Submission.Transport.toSpanMap ℒ w ∈ M
      apply (hp (Submission.Transport.toSpanMap ℒ w)).mpr
      constructor
      · exact Submodule.mem_map.mpr ⟨w, hw_dual, rfl⟩
      · rw [hrealSpan_M]
        exact Submodule.mem_map_of_mem hwSpan
  rcases dual_coarea_fullrank T hT M' hp' with ⟨_, hfin', hdet'⟩
  let K' : Submodule ℤ (EuclideanSpace ℝ (Fin (Module.finrank ℤ ℒ))) :=
    T ⊓ (realSpan M')ᗮ.restrictScalars ℤ
  have : DiscreteTopology K' :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := Module.finrank ℤ ℒ)
      (ℒ := T) (ℒ' := K') inf_le_left
  have hK'_map : K'.map ((Submission.Transport.toSpanMap ℒ).restrictScalars ℤ) = K := by
    apply le_antisymm
    · intro x hx
      rcases Submodule.mem_map.mp hx with ⟨w, hw, rfl⟩
      refine ⟨Submission.Transport.toSpanMap_mem_lattice ℒ hw.1, ?_⟩
      change Submission.Transport.toSpanMap ℒ w ∈ (realSpan M)ᗮ
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [hrealSpan_M] at hy
      rcases Submodule.mem_map.mp hy with ⟨u, hu, rfl⟩
      rw [Submission.Transport.toSpanMap_inner ℒ u w]
      exact (Submodule.mem_orthogonal (realSpan M') w).1 hw.2 u hu
    · intro x hx
      have hxSpan : x ∈ realSpan ℒ := mem_realSpan hx.1
      let w := Submission.Transport.realSpanIso ℒ ⟨x, hxSpan⟩
      refine Submodule.mem_map.mpr ⟨w, ⟨?_, ?_⟩, toSpanMap_realSpanIso_eq ℒ hxSpan⟩
      · have hxT : (Submission.Transport.latticeEquiv ℒ ⟨x, hx.1⟩ :
            EuclideanSpace ℝ (Fin (Module.finrank ℤ ℒ))) = w :=
          Submission.Transport.latticeEquiv_coe ℒ ⟨x, hx.1⟩
        rw [← hxT]
        exact (Submission.Transport.latticeEquiv ℒ ⟨x, hx.1⟩).2
      · change w ∈ (realSpan M')ᗮ
        rw [Submodule.mem_orthogonal]
        intro u hu
        have hu' : Submission.Transport.toSpanMap ℒ u ∈ realSpan M := by
          rw [hrealSpan_M]
          exact Submodule.mem_map_of_mem hu
        rw [← Submission.Transport.toSpanMap_inner ℒ u w, toSpanMap_realSpanIso_eq ℒ hxSpan]
        exact (Submodule.mem_orthogonal (realSpan M) x).1 hx.2 _ hu'
  have : DiscreteTopology (M'.map ((Submission.Transport.toSpanMap ℒ).restrictScalars ℤ)) := by
    rw [hM'_map]
    infer_instance
  have : DiscreteTopology (K'.map ((Submission.Transport.toSpanMap ℒ).restrictScalars ℤ)) := by
    rw [hK'_map]
    infer_instance
  have hdet_M : determinant M = determinant M' := by
    calc
      determinant M
          = determinant (M'.map ((Submission.Transport.toSpanMap ℒ).restrictScalars ℤ)) :=
            Submission.Uncrossing.det_eq_of_eq hM'_map.symm
      _ = determinant M' := det_map_toSpanMap ℒ M'
  have hdet_K : determinant K = determinant K' := by
    calc
      determinant K
          = determinant (K'.map ((Submission.Transport.toSpanMap ℒ).restrictScalars ℤ)) :=
            Submission.Uncrossing.det_eq_of_eq hK'_map.symm
      _ = determinant K' := det_map_toSpanMap ℒ K'
  have hfin_M : Module.finrank ℤ M = Module.finrank ℤ M' := by
    rw [← hM'_map]
    have hbij : Function.Bijective
        (((Submission.Transport.toSpanMap ℒ).restrictScalars ℤ).submoduleMap M') := by
      constructor
      · intro a b hab
        apply Subtype.ext
        exact Submission.Transport.toSpanMap_injective ℒ
          (congrArg (fun z : M'.map ((Submission.Transport.toSpanMap ℒ).restrictScalars ℤ) =>
            (z : EuclideanSpace ℝ (Fin n))) hab)
      · rintro ⟨y, hy⟩
        rcases Submodule.mem_map.mp hy with ⟨w, hw, rfl⟩
        exact ⟨⟨w, hw⟩, rfl⟩
    exact (LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ hbij)).symm
  have hfin_K : Module.finrank ℤ K = Module.finrank ℤ K' := by
    rw [← hK'_map]
    have hbij : Function.Bijective
        (((Submission.Transport.toSpanMap ℒ).restrictScalars ℤ).submoduleMap K') := by
      constructor
      · intro a b hab
        apply Subtype.ext
        exact Submission.Transport.toSpanMap_injective ℒ
          (congrArg (fun z : K'.map ((Submission.Transport.toSpanMap ℒ).restrictScalars ℤ) =>
            (z : EuclideanSpace ℝ (Fin n))) hab)
      · rintro ⟨y, hy⟩
        rcases Submodule.mem_map.mp hy with ⟨w, hw, rfl⟩
        exact ⟨⟨w, hw⟩, rfl⟩
    exact (LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ hbij)).symm
  have hprim_K : Primitive K ℒ := primitive_inter_real_subspace ℒ (realSpan M)ᗮ
  refine ⟨hprim_K, ?_, ?_⟩
  · rw [hfin_M, hfin_K, hfin', Submission.Transport.finrank_transLattice ℒ]
  · rw [hdet_M, hdet_K, hdet', Submission.Transport.det_transported ℒ]

/-- For a primitive sublattice `M` of `ℒ`, the lattice `N = dualInSpan ℒ ∩ (realSpan M)⊥` is
primitive in `dualInSpan ℒ`, `rank N + rank M = rank ℒ`, and `det N = det M / det ℒ`. -/
theorem dual_coarea_det_orth {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ]
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology M]
    (hp : Primitive M ℒ) :
    let N : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
      dualInSpan ℒ ⊓ (realSpan M)ᗮ.restrictScalars ℤ
    have : DiscreteTopology N :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n)
        (ℒ := dualInSpan ℒ) (ℒ' := N) inf_le_left
    Primitive N (dualInSpan ℒ) ∧
    Module.finrank ℤ N + Module.finrank ℤ M = Module.finrank ℤ ℒ ∧
    determinant N = determinant M / determinant ℒ := by
  let N : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
    dualInSpan ℒ ⊓ (realSpan M)ᗮ.restrictScalars ℤ
  have : DiscreteTopology N :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n)
      (ℒ := dualInSpan ℒ) (ℒ' := N) inf_le_left
  have hp' : Primitive M (dualInSpan (dualInSpan ℒ)) := by
    rwa [dualInSpan_involutive ℒ]
  have hco := dual_coarea_det (dualInSpan ℒ) M hp'
  dsimp only at hco ⊢
  have hKeq : (dualInSpan ℒ ⊓ (realSpan M)ᗮ.restrictScalars ℤ) = N := rfl
  have hdet_dual : determinant (dualInSpan ℒ) = 1 / determinant ℒ := det_dualInSpan ℒ
  have hfin_dual : Module.finrank ℤ (dualInSpan ℒ) = Module.finrank ℤ ℒ :=
    finrank_dualInSpan ℒ
  have hdetN : determinant N = determinant M / determinant ℒ := by
    have hLpos : determinant ℒ ≠ 0 := (Submission.Uncrossing.det_pos (L := ℒ)).ne'
    have hMpos : determinant M ≠ 0 := (Submission.Uncrossing.det_pos (L := M)).ne'
    have hNpos : determinant N ≠ 0 := (Submission.Uncrossing.det_pos (L := N)).ne'
    have hco_det := hco.2.2
    rw [hdet_dual] at hco_det
    field_simp [hLpos, hMpos, hNpos] at hco_det ⊢
    linarith
  refine ⟨hco.1, ?_, hdetN⟩
  have hco_fin := hco.2.1
  rw [hfin_dual] at hco_fin
  omega

/-- A closed ball contains finitely many points of the translate `t₀ + ℒ`. -/
theorem translate_ball_finite {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ]
    (t₀ c : EuclideanSpace ℝ (Fin n)) (B : ℝ) :
    ({x : EuclideanSpace ℝ (Fin n) | x - t₀ ∈ ℒ} ∩ Metric.closedBall c B).Finite := by
  have hclosed : IsClosed (ℒ : Set (EuclideanSpace ℝ (Fin n))) :=
    @AddSubgroup.isClosed_of_discreteTopology _ _ _ _ _ ℒ.toAddSubgroup inferInstance
  have hfin_ball : (Metric.closedBall (c - t₀) B ∩
      (ℒ : Set (EuclideanSpace ℝ (Fin n)))).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall hclosed
  refine hfin_ball.of_injOn (f := fun x : EuclideanSpace ℝ (Fin n) => x - t₀) ?_ ?_
  · intro x hx
    refine ⟨?_, hx.1⟩
    have hdist : dist (x - t₀) (c - t₀) = dist x c := dist_sub_right x c t₀
    rw [Metric.mem_closedBall, hdist]
    exact hx.2
  · intro x _ y _ hxy
    exact sub_left_inj.mp hxy

/-- For `s > 0`, a closed ball of radius `B` contains at most `e^{πB²/s²} ρ_s(ℒ)` points of
the translate `t₀ + ℒ`. -/
theorem translate_ball_ncard_le_gaussianMass {n : ℕ}
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ]
    (t₀ c : EuclideanSpace ℝ (Fin n)) (B s : ℝ) (hs : 0 < s) :
    (({x : EuclideanSpace ℝ (Fin n) | x - t₀ ∈ ℒ} ∩ Metric.closedBall c B).ncard : ℝ)
      ≤
      Real.exp (Real.pi * B ^ 2 / s ^ 2) * ρ s ℒ := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let S_L : Set ℒ := {y : ℒ | ‖(y : E) - (c - t₀)‖ ≤ B}
  have himg : (fun y : ℒ => t₀ + (y : E)) '' S_L =
      ({x : E | x - t₀ ∈ ℒ} ∩ Metric.closedBall c B) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨by simp, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : t₀ + (y : E) - c = (y : E) - (c - t₀) := by abel
      rw [hsub]
      exact hy
    · rintro ⟨hxL, hxB⟩
      refine ⟨⟨x - t₀, hxL⟩, ?_, add_sub_cancel t₀ x⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hxB
      have hsub : (x - t₀) - (c - t₀) = x - c := by abel
      change ‖(x - t₀) - (c - t₀)‖ ≤ B
      rw [hsub]
      exact hxB
  have hinj : Function.Injective (fun y : ℒ => t₀ + (y : E)) :=
    (add_right_injective t₀).comp Subtype.coe_injective
  have hncard : ({x : E | x - t₀ ∈ ℒ} ∩ Metric.closedBall c B).ncard = S_L.ncard := by
    rw [← himg, Set.ncard_image_of_injective S_L hinj]
  have hfin_ball := translate_ball_finite ℒ t₀ c B
  have hfin_SL : S_L.Finite := by
    rw [← himg] at hfin_ball
    exact hfin_ball.of_finite_image hinj.injOn
  rw [hncard, Set.ncard_eq_toFinset_card S_L hfin_SL]
  have hpt : ∀ y ∈ hfin_SL.toFinset,
      Real.exp (-Real.pi * B ^ 2 / s ^ 2) ≤
        Real.exp (-Real.pi * ‖(y : E) - (c - t₀)‖ ^ 2 / s ^ 2) := by
    intro y hy
    have hyS : ‖(y : E) - (c - t₀)‖ ≤ B := (Set.Finite.mem_toFinset hfin_SL).1 hy
    have hsq : ‖(y : E) - (c - t₀)‖ ^ 2 ≤ B ^ 2 := by
      nlinarith [norm_nonneg ((y : E) - (c - t₀))]
    rw [Real.exp_le_exp]
    have hcoef : 0 ≤ Real.pi / s ^ 2 := (div_pos Real.pi_pos (sq_pos_of_ne_zero hs.ne')).le
    have hmul := mul_le_mul_of_nonneg_left hsq hcoef
    calc
      -Real.pi * B ^ 2 / s ^ 2 = -(Real.pi / s ^ 2 * B ^ 2) := by ring
      _ ≤ -(Real.pi / s ^ 2 * ‖(y : E) - (c - t₀)‖ ^ 2) := by linarith
      _ = -Real.pi * ‖(y : E) - (c - t₀)‖ ^ 2 / s ^ 2 := by ring
  have hsum_le : (hfin_SL.toFinset.card : ℝ) * Real.exp (-Real.pi * B ^ 2 / s ^ 2) ≤
      ∑ y ∈ hfin_SL.toFinset, Real.exp (-Real.pi * ‖(y : E) - (c - t₀)‖ ^ 2 / s ^ 2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hpt
  have htsum_le :
      (∑ y ∈ hfin_SL.toFinset, Real.exp (-Real.pi * ‖(y : E) - (c - t₀)‖ ^ 2 / s ^ 2)) ≤
        ∑' y : ℒ, Real.exp (-Real.pi * ‖(y : E) - (c - t₀)‖ ^ 2 / s ^ 2) :=
    Summable.sum_le_tsum hfin_SL.toFinset (fun _ _ => (Real.exp_pos _).le)
      (summable_translate_gaussianMass ℒ hs.ne' (c - t₀))
  have hmass := le_trans hsum_le (le_trans htsum_le (translate_mass_le_of_sublattice ℒ hs
    (c - t₀)))
  have hexp_pos : 0 < Real.exp (Real.pi * B ^ 2 / s ^ 2) := Real.exp_pos _
  have hmul_pos := mul_le_mul_of_nonneg_left hmass hexp_pos.le
  have hcancel : Real.exp (Real.pi * B ^ 2 / s ^ 2) *
      ((hfin_SL.toFinset.card : ℝ) * Real.exp (-Real.pi * B ^ 2 / s ^ 2)) =
      (hfin_SL.toFinset.card : ℝ) := by
    calc
      Real.exp (Real.pi * B ^ 2 / s ^ 2) *
          ((hfin_SL.toFinset.card : ℝ) * Real.exp (-Real.pi * B ^ 2 / s ^ 2))
          = (hfin_SL.toFinset.card : ℝ) *
              (Real.exp (Real.pi * B ^ 2 / s ^ 2) * Real.exp (-Real.pi * B ^ 2 / s ^ 2)) := by ring
      _ = (hfin_SL.toFinset.card : ℝ) *
            Real.exp (Real.pi * B ^ 2 / s ^ 2 + (-Real.pi * B ^ 2 / s ^ 2)) := by
            rw [← Real.exp_add]
      _ = (hfin_SL.toFinset.card : ℝ) := by
            rw [show Real.pi * B ^ 2 / s ^ 2 + (-Real.pi * B ^ 2 / s ^ 2) = 0 by ring,
              Real.exp_zero, mul_one]
  exact hcancel ▸ hmul_pos

end DualInSpan

end HadamardCount.LatticePoints
