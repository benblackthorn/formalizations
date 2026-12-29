module

public import Cyc22L198Graph
public import Mathlib.Topology.Defs.Filter
import Cyc22L198NearbyCovectorLimit
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Basic

public section

namespace RF.CyclicRootRoles.At22.Nearby
open Filter
open scoped Topology BigOperators
noncomputable section

/-- The original pole-free lift at the chosen covector pivot, on the
    same epsilon and primal representative. -/
@[expose] def criticalLift (h : Weight) (m : Mark) (t : ℂ) (x : Vec) : MovingSlot → ℂ
  | none => t
  | some none => form m x / perturb h t m
  | some (some (.inl j)) => x j
  | some (some (.inr j)) => (form m x / perturb h t m) * (perturb h t j / form j x)

attribute [local irreducible] labels

/-- All original normalized pole-free critical lifts approaching the
    chosen primal point approach its actual saturated-graph point. -/
theorem critical_lift_tendsto {h : Weight} {i : G} {m : Mark} {z : Pair} {r : Mask}
    (hr : r ∈ labels) (point : atBoundary h i m z) (read : reads z r)
    {ι : Type*} {l : Filter ι} {t : ι → ℂ} {x : ι → Vec}
    (ht : Tendsto t l (𝓝 0)) (hx : Tendsto x l (𝓝 z.1))
    (stationary : ∀ᶠ k in l,
      (∀ j, form j (x k) ≠ 0) ∧
        dependence (fun j => perturb h (t k) j / form j (x k))) :
    Tendsto (fun k => criticalLift h m (t k) (x k)) l (𝓝 (evaluateAt z)) := by
  let w (j : Mark) (k : ι) := perturb h (t k) j
  let g (k : ι) := form m (x k) / w m k
  let d (k : ι) (j : Mark) := g k * (w j k / form j (x k))
  have cnz (j : Mark) : central j ≠ 0 := by
    cases j <;> simp [central]
  have wt (j : Mark) : Tendsto (w j) l (𝓝 (central j)) := by
    have q : Tendsto (fun k => central j + t k * h j) l
        (𝓝 (central j + (0 : ℂ) * h j)) :=
      tendsto_const_nhds.add (ht.mul tendsto_const_nhds)
    simpa only [w, perturb, zero_mul, add_zero] using q
  have ft (j : Mark) : Tendsto (fun k => form j (x k)) l (𝓝 (form j z.1)) := by
    have con : Continuous (form j) := by
      unfold form
      fun_prop
    exact con.continuousAt.tendsto.comp hx
  have hm : selected r m :=
    (read.2 m).mp (fun e => one_ne_zero (point.2.1.symm.trans e))
  have gm : Tendsto g l (𝓝 0) := by
    have z0 : form m z.1 = 0 := (read.1 m).mpr hm
    simpa only [g, z0, zero_div] using! (ft m).div (wt m) (cnz m)
  have all_rows : ∀ᶠ k in l, dependence (d k) ∧ d k m = 1 := by
    refine (stationary.and ((wt m).eventually_ne (cnz m))).mono fun k ⟨crit, nz⟩ => ?_
    refine ⟨?_, ?_⟩
    · intro a
      calc
        _ = g k * (∑ j : Mark, (w j k / form j (x k)) * coefficient j a) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          exact mul_assoc _ _ _
        _ = 0 := by
          have hzero : (∑ j : Mark, (w j k / form j (x k)) * coefficient j a) = 0 :=
            crit.2 a
          rw [hzero, mul_zero]
    change (form m (x k) / w m k) * (w m k / form m (x k)) = 1
    rw [div_mul_div_comm, mul_comm (form m (x k)) (w m k),
      div_self (mul_ne_zero nz (crit.1 m))]
  have outside (j : Mark) (out : ¬selected r j) :
      Tendsto (fun k => d k j) l (𝓝 0) := by
    have nz : form j z.1 ≠ 0 := fun f => out ((read.1 j).mp f)
    simpa only [d, zero_mul] using! gm.mul ((wt j).div (ft j) nz)
  have norm := normalized_covector_limit hr point read all_rows outside
  apply tendsto_pi_nhds.mpr
  intro j
  cases j with
  | none => exact ht
  | some s =>
    cases s with
    | none => exact gm
    | some j =>
      rcases j with j | j
      · exact tendsto_pi_nhds.mp hx j
      exact tendsto_pi_nhds.mp norm j

end
end RF.CyclicRootRoles.At22.Nearby
