/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.Density.MaximizerDensity
public import HadamardCount.LatticePoints.Gaussian.LatticeProjection
public import HadamardCount.Statements.LatticePoints
import HadamardCount.LatticePoints.Gaussian.DualWeaklyStable
import HadamardCount.LatticePoints.PenalizedMaximizer.PenalizedMaximizerTrial
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Gluing periodic densities, and the induction on dimension

For a subspace `V`, a `PeriodicDensity` for the sublattice `L ∩ V` (`latticeInSubspace L V`)
and one for the projection of `L` onto `Vᗮ` (`projectedLattice L V`) multiply to a
`PeriodicDensity` for `L` with the same `α` (`PeriodicDensity.glue`). The sum over `L`
splits into a sum over the projected lattice and, for each of its points, a sum over a
translate of `L ∩ V`. Induction on the dimension then gives a `PeriodicDensity` with
curvature `2π/e` for every lattice of full rank whose dual is weakly stable
(`periodicDensity_of_dualWeaklyStable`): a nonzero maximizer of the penalized Gaussian
mass gives `V` of positive dimension, and the projected lattice again has weakly stable
dual.
-/

public section

noncomputable section
open Module MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace
namespace HadamardCount.LatticePoints.Density

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem projected_surjects (L : Submodule ℤ E) (V : Submodule ℝ E) :
    ∀ p : projectedLattice L V, ∃ z : L, residualProjection V (z:E) = (p:Vᗮ) := by
  intro p
  obtain ⟨z,hz,he⟩ := p.property
  exact ⟨⟨z,hz⟩,he⟩

private def projectionRepresentative (L : Submodule ℤ E) (V : Submodule ℝ E)
    (p : projectedLattice L V) : L := Classical.choose (projected_surjects L V p)

private theorem projectionRepresentative_spec (L : Submodule ℤ E) (V : Submodule ℝ E)
    (p : projectedLattice L V) :
    residualProjection V (projectionRepresentative L V p:E) = (p:Vᗮ) :=
  Classical.choose_spec (projected_surjects L V p)

private def preimageAdd (L : Submodule ℤ E) (V : Submodule ℝ E)
    (d : projectedLattice L V × latticeInSubspace L V) : L :=
  ⟨(projectionRepresentative L V d.1:E)+((d.2:V):E),
    L.add_mem (projectionRepresentative L V d.1).property d.2.property⟩

private theorem preimageAdd_project (L : Submodule ℤ E) (V : Submodule ℝ E)
    (d : projectedLattice L V × latticeInSubspace L V) :
    residualProjection V (preimageAdd L V d:E) = (d.1:Vᗮ) := by
  change residualProjection V ((projectionRepresentative L V d.1:E)+((d.2:V):E)) = _
  rw [map_add, projectionRepresentative_spec, residualProjection_latticeInSubspace, add_zero]

private def preimageEquiv (L : Submodule ℤ E) (V : Submodule ℝ E) :
    (projectedLattice L V × latticeInSubspace L V) ≃ L := by
  apply Equiv.ofBijective (preimageAdd L V)
  constructor
  · rintro ⟨p,s⟩ ⟨q,t⟩ h
    have hpq : p=q := by
      apply Subtype.ext
      exact (preimageAdd_project L V (p,s)).symm.trans
        ((congrArg (fun z:L => residualProjection V (z:E)) h).trans
          (preimageAdd_project L V (q,t)))
    subst q
    have hst : s=t := by
      apply Subtype.ext
      apply Subtype.ext
      exact add_left_cancel (congrArg (fun z:L => (z:E)) h)
    rw [hst]
  · intro z
    let p : projectedLattice L V := ⟨residualProjection V (z:E), ⟨(z:E),z.property,rfl⟩⟩
    let w : E := (z:E)-(projectionRepresentative L V p:E)
    have hP : residualProjection V w=0 := by
      rw [show w=(z:E)-(projectionRepresentative L V p:E) from rfl, map_sub,
        projectionRepresentative_spec]
      exact sub_self _
    have hwV : w ∈ V := by
      have he := congrArg (fun x:Vᗮ => (x:E)) hP
      change w-(V.orthogonalProjectionOnto w:E)=0 at he
      exact (sub_eq_zero.mp he).symm ▸ (V.orthogonalProjectionOnto w).property
    let s : latticeInSubspace L V :=
      ⟨⟨w,hwV⟩, L.sub_mem z.property (projectionRepresentative L V p).property⟩
    refine ⟨(p,s), Subtype.ext ?_⟩
    change (projectionRepresentative L V p:E)+((s:V):E)=(z:E)
    dsimp only [s,w]
    abel

theorem projection_norm_sq_sum (V : Submodule ℝ E) (x : E) :
    ‖V.orthogonalProjectionOnto x‖^2+‖residualProjection V x‖^2=‖x‖^2 := by
  let v := V.orthogonalProjectionOnto x
  let w := residualProjection V x
  have hA : (v:E)+(w:E)=x := by
    change (v:E)+(x-(v:E))=x
    abel
  have h := norm_add_sq_real (v:E) (w:E)
  rw [hA, (Submodule.mem_orthogonal _ _).mp w.property _ v.property, mul_zero, add_zero] at h
  change _ = ‖x‖^2
  exact h.symm

/-- For a `PeriodicDensity` `f` for `L ∩ V` and `g` for the projection of `L` onto `Vᗮ`,
the product `x ↦ f(P_V x) g(P_{Vᗮ} x)` of their values at the two orthogonal projections
is a `PeriodicDensity` for `L` with the same `α`. -/
@[expose]
def PeriodicDensity.glue {α : ℝ} {L : Submodule ℤ E} (V : Submodule ℝ E)
    (f : PeriodicDensity α (latticeInSubspace L V)) (g : PeriodicDensity α (projectedLattice L V)) :
    PeriodicDensity α L where
  f x := f.f (V.orthogonalProjectionOnto x) * g.f (residualProjection V x)
  positive x := mul_pos (f.positive _) (g.positive _)
  smooth := by
    exact (f.smooth.comp V.orthogonalProjectionOnto.contDiff).mul
      (g.smooth.comp (residualProjection V).toContinuousLinearMap.contDiff)
  even x := by
    simp only [map_neg, f.even, g.even]
  curvature := by
    let P := residualProjection V
    let U := V.orthogonalProjectionOnto
    let h := fun x : E => f.f (U x) * g.f (P x)
    have hf := ConvexOn.comp_linearMap f.curvature U.toLinearMap
    have hg := ConvexOn.comp_linearMap g.curvature P
    rw [preimage_univ] at hf hg
    have he := hf.add hg
    have hfun :
        (fun x : E => -Real.log (h x) - α / 2 * ‖x‖ ^ 2) =
          ((fun y : V => -Real.log (f.f y) - α / 2 * ‖y‖ ^ 2) ∘ (U : E → V)) +
          ((fun y : Vᗮ => -Real.log (g.f y) - α / 2 * ‖y‖ ^ 2) ∘ (P : E → Vᗮ)) := by
      funext x
      change -Real.log (f.f (U x) * g.f (P x)) - α / 2 * ‖x‖ ^ 2 =
        (-Real.log (f.f (U x)) - α / 2 * ‖U x‖ ^ 2) +
          (-Real.log (g.f (P x)) - α / 2 * ‖P x‖ ^ 2)
      rw [Real.log_mul (f.positive _).ne' (g.positive _).ne', ← projection_norm_sq_sum V x]
      ring
    unfold StrongLogConcavity
    change ConvexOn ℝ univ (fun x : E => -Real.log (h x) - α / 2 * ‖x‖ ^ 2)
    rw [hfun]
    exact he
  period x := by
    let P := residualProjection V
    let U := V.orthogonalProjectionOnto
    let h := fun x : E => f.f (U x) * g.f (P x)
    let e := preimageEquiv L V
    change (∑' z : L, ENNReal.ofReal (h ((z : E) + x))) = 1
    calc
      _ = ∑' b : projectedLattice L V × latticeInSubspace L V,
          ENNReal.ofReal (h ((e b : E) + x)) :=
        (e.tsum_eq (fun z : L => ENNReal.ofReal (h ((z : E) + x)))).symm
      _ = ∑' p : projectedLattice L V, ∑' q : latticeInSubspace L V,
          ENNReal.ofReal (h ((e (p, q) : E) + x)) := tsum_prod'
      _ = ∑' p : projectedLattice L V, ENNReal.ofReal (g.f ((p : Vᗮ) + P x)) := by
        apply tsum_congr
        intro p
        have hP (q : latticeInSubspace L V) : P ((e (p, q) : E) + x) = (p : Vᗮ) + P x := by
          rw [map_add]
          have hP' : P (e (p, q) : E) = (p : Vᗮ) := preimageAdd_project L V (p, q)
          rw [hP']
        have hU (q : latticeInSubspace L V) :
            U ((e (p, q) : E) + x) = (q : V) + U ((projectionRepresentative L V p : E) + x) := by
          have hR : (e (p, q) : E) + x =
            ((q : V) : E) + ((projectionRepresentative L V p : E) + x) := by
            change (projectionRepresentative L V p : E) + ((q : V) : E) + x = _
            abel
          rw [hR, map_add]
          exact congrArg (fun y : V => y + U ((projectionRepresentative L V p : E) + x))
            (V.orthogonalProjectionOnto_mem_subspace_eq_self (q : V))
        have he (q : latticeInSubspace L V) :
            ENNReal.ofReal (h ((e (p, q) : E) + x)) =
              ENNReal.ofReal (f.f ((q : V) + U ((projectionRepresentative L V p : E) + x))) *
                ENNReal.ofReal (g.f ((p : Vᗮ) + P x)) := by
          dsimp only [h]
          rw [hP q, hU q, ENNReal.ofReal_mul (f.positive _).le]
        rw [tsum_congr he, ENNReal.tsum_mul_right, f.period, one_mul]
      _ = 1 := g.period (P x)

/-- In dimension `m`, every lattice of full rank whose dual is weakly stable has a
`PeriodicDensity` with curvature `2π/e`. The proof is by strong induction on `m`: the span
of a nonzero maximizer has positive dimension, so the projected lattice lies in a space
of smaller dimension. -/
theorem periodicDensity_of_dualWeaklyStable_aux (m : ℕ) :
    ∀ {D : Type u} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
      [MeasurableSpace D] [BorelSpace D], finrank ℝ D=m → ∀ (L:Submodule ℤ D)
      [DiscreteTopology L] [IsZLattice ℝ L], DualWeaklyStable L →
      Nonempty (PeriodicDensity densityCurvature L) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro D _ _ _ _ _ hd L _ _ hweak
    by_cases hp : 0 < finrank ℝ D
    · let b := (Module.finBasis ℤ L).ofZLatticeBasis ℝ L
      have hb : Submodule.span ℤ (Set.range b)=L :=
        (Module.finBasis ℤ L).ofZLatticeBasis_span ℝ _
      have hc := dualWeaklyStable_covolume b (hb.symm ▸ hweak)
      obtain ⟨B,hB,-,hbest⟩ :=
        exists_penalized_maximizer_of_covolume b hc hp densityParameter_pos densityParameter_exp.le
      obtain ⟨k,v,hblock⟩ := maximizer_latticeInSubspace_basis b densityParameter_pos B hbest
      let V := familySpan B
      have hV : 0 < finrank ℝ V := by
        apply Module.finrank_pos_iff_exists_ne_zero.mpr
        obtain ⟨i,hi⟩ := Function.ne_iff.mp hB
        exact ⟨⟨B i,Submodule.subset_span (Set.mem_range_self i)⟩,
          fun h => hi (congrArg Subtype.val h)⟩
      have hv : Submodule.span ℤ (Set.range v) = latticeInSubspace L V := by
        have h := hblock
        change Set.range (fun z => V.subtype (basisIntegerMap v.equivFunL.symm z)) =
          Set.range (basisIntegerMap b.equivFunL.symm) ∩ (V:Set D) at h
        rw [Set.range_comp',range_basisIntegerMap v,range_basisIntegerMap b,hb,
          ←latticeInSubspace_image L V] at h
        exact SetLike.coe_injective ((Set.image_injective.mpr V.subtype_injective) h)
      obtain ⟨R,hR⟩ := (ZSpan.fundamentalDomain_isBounded v).exists_norm_le
      have hcover (x:V) : ∃ z:V, z∈latticeInSubspace L V ∧ ‖z+x‖ ≤ R := by
        obtain ⟨z,hz,_⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain v x
        exact ⟨(z:V),hv ▸ z.property,hR _ hz⟩
      have : DiscreteTopology (projectedLattice L V) :=
        projectedLattice_discrete_of_subspace_cover L V _ hcover
      have : IsZLattice ℝ (projectedLattice L V) := ⟨projectedLattice_spans L V
        (IsZLattice.span_top (K:=ℝ) (L:=L))⟩
      have hdim := V.finrank_add_finrank_orthogonal
      have hlt : finrank ℝ Vᗮ < m := by omega
      let : MeasurableSpace Vᗮ := borel _
      have : BorelSpace Vᗮ := ⟨rfl⟩
      obtain ⟨g⟩ := ih (finrank ℝ Vᗮ) hlt (D:=Vᗮ) rfl (projectedLattice L V)
        (hweak.project V)
      let f : PeriodicDensity densityCurvature (latticeInSubspace L V) :=
        hv ▸ maximizerDensity b B hbest v hblock
      exact ⟨PeriodicDensity.glue V f g⟩
    · have hz (x:D) : x=0 := by
        by_contra h
        exact hp (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x,h⟩)
      exact ⟨⟨fun _ => 1,fun _ => zero_lt_one, contDiff_const,fun _ => rfl,by
        simpa [StrongLogConcavity,hz] using
          (convexOn_const (0:ℝ) (convex_univ : Convex ℝ (univ:Set D))),
        fun _ => by
          rw [tsum_eq_single (0:L)]
          · simp
          · intro t ht
            exact False.elim (ht (Subtype.ext (hz (t:D))))
      ⟩⟩

/-- Every lattice of full rank whose dual is weakly stable has a `PeriodicDensity` with
curvature `2π/e`. -/
theorem periodicDensity_of_dualWeaklyStable [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (h : DualWeaklyStable L) :
    Nonempty (PeriodicDensity densityCurvature L) :=
  periodicDensity_of_dualWeaklyStable_aux (finrank ℝ E) rfl L h

end HadamardCount.LatticePoints.Density
