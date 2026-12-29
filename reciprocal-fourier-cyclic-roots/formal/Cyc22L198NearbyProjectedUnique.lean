module

public import Cyc22L198NearbyImplicit
import Cyc22L198NearbyOriginalChartOpen
import Mathlib.Topology.Constructions
import Mathlib.Topology.NhdsWithin

public section

namespace RF.CyclicRootRoles.At22.Nearby
open MvPolynomial Filter
open scoped Topology BigOperators
noncomputable section
attribute [local irreducible] labels

/-- Point-level descent on the original open, with no time-zero
    rechart or different affine point used for the limiting statement. -/
theorem raw_chart_stationary (h : Weight) (i : G) (m : Mark) (y : MovingSlot → ℂ)
    (raw : ∀ f ∈ graphIdeal h i m, eval y f = 0)
    (hg : y (.some none) ≠ 0) (hw : ∀ j, perturb h (y none) j ≠ 0) :
    let x : Vec := fun a => y (.some (.some (.inl a)))
    x i = 1 ∧ (∀ j, form j x ≠ 0) ∧
      dependence (fun j => perturb h (y none) j / form j x) := by
  let x : Vec := fun a => y (.some (.some (.inl a)))
  let c : Weight := fun j => y (.some (.some (.inr j)))
  let t := y none
  let g := y (.some none)
  let w := perturb h t
  have at_i : x i = 1 := by
    have s := raw (position i - 1) (Ideal.subset_span (Or.inl rfl))
    rw [map_sub, map_one, position, eval_X, sub_eq_zero] at s
    exact s
  have row (j : Mark) : form j x * c j = g * w j := by
    have s := raw (movingForm j * reciprocal j - gVar * movingWeight h j)
      (Ideal.subset_span (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))))
    simpa only [map_sub, map_mul, movingForm, movingWeight, form, x, c, w, t, g,
      perturb, position, reciprocal, epsVar, gVar, map_sum, map_add, eval_X, eval_C,
      sub_eq_zero] using s
  have live (j : Mark) : form j x ≠ 0 := by
    intro e
    have s := row j
    rw [e, zero_mul] at s
    exact mul_ne_zero hg (hw j) s.symm
  have cov (j : Mark) : c j = g * (w j / form j x) :=
    ((eq_div_iff (live j)).mpr ((mul_comm _ _).trans (row j))).trans (mul_div_assoc _ _ _)
  refine ⟨at_i, live, ?_⟩
  intro a
  have ann : (∑ j : Mark, coefficient j a * c j) = 0 := by
    have s := raw (∑ j : Mark, C (coefficient j a) * reciprocal j)
      (Ideal.subset_span (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))))
    simpa only [map_sum, map_mul, eval_C, reciprocal, eval_X, c] using s
  have prod : g * (∑ j : Mark, (w j / form j x) * coefficient j a) = 0 := by
    rw [← ann, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [cov j]
    ac_rfl
  exact (mul_eq_zero.mp prod).resolve_left hg

/-- Local uniqueness in the primal coordinates against arbitrary
    normalized pole-free points, not just competitors already lifted
    into an assumed small conormal neighbourhood. -/
theorem eventually_projected_unique
    {h : Weight} {i : G} {m : Mark} {z : Pair} {r : Mask}
    (hr : r ∈ labels) (point : atBoundary h i m z) (read : reads z r)
    (ψ : ℂ → (Option Slot → ℂ))
    (unique : ∀ᶠ v : ℂ × (Option Slot → ℂ) in
        𝓝 ((0 : ℂ), fun j => evaluateAt z (.some j)),
      (∀ f ∈ graphClosure h i m, eval (splitPoint v.1 v.2) f = 0) → ψ v.1 = v.2) :
    ∀ᶠ v : ℂ × Vec in 𝓝 ((0 : ℂ), z.1),
      v.1 ≠ 0 → perturb h v.1 m ≠ 0 → v.2 i = 1 →
      (∀ j, form j v.2 ≠ 0) →
      dependence (fun j => perturb h v.1 j / form j v.2) →
      v.2 = fun j => ψ v.1 (.some (.inl j)) := by
  let S : Set (ℂ × Vec) := {v |
    v.1 ≠ 0 ∧ perturb h v.1 m ≠ 0 ∧ v.2 i = 1 ∧ (∀ j, form j v.2 ≠ 0) ∧
      dependence (fun j => perturb h v.1 j / form j v.2)}
  let l := 𝓝[S] ((0 : ℂ), z.1)
  have membership : ∀ᶠ v in l, v ∈ S := self_mem_nhdsWithin
  have eps : Tendsto (Prod.fst : ℂ × Vec → ℂ) l (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have primal : Tendsto (Prod.snd : ℂ × Vec → Vec) l (𝓝 z.1) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have all_slots := critical_lift_tendsto hr point read eps primal
    (membership.mono fun u hu => hu.2.2.2)
  let V (v : ℂ × Vec) (j : Option Slot) := criticalLift h m v.1 v.2 (.some j)
  have vert : Tendsto V l (𝓝 (fun j => evaluateAt z (.some j))) :=
    tendsto_pi_nhds.mpr (fun j => tendsto_pi_nhds.mp all_slots (.some j))
  have pair : Tendsto (fun v => (v.1, V v)) l
      (𝓝 ((0 : ℂ), fun j => evaluateAt z (.some j))) := eps.prodMk_nhds vert
  have out : ∀ᶠ v in l, v.2 = fun j => ψ v.1 (.some (.inl j)) := by
    refine ((pair.eventually unique).and membership).mono fun v ⟨use, hv⟩ => ?_
    have full : splitPoint v.1 (V v) = criticalLift h m v.1 v.2 := by
      funext j
      cases j <;> rfl
    have e := use (fun f hf => by
      rw [full]
      exact critical_lift_saturated v.1 v.2 hv.1 hv.2.1 hv.2.2.1
        hv.2.2.2.1 hv.2.2.2.2 f hf)
    funext j
    exact (congrFun e (.some (.inl j))).symm
  exact (eventually_nhdsWithin_iff.mp out).mono
    fun _ hv n w xi forms dep => hv ⟨n, w, xi, forms, dep⟩

end
end RF.CyclicRootRoles.At22.Nearby
