module

public import Cyc22L198NearbyCriticalLift
import Cyc22L198FixedLabel
import Cyc22L198OutsideEvaluate
import Cyc22L198UnitOpenDescent
import Cyc22L198ZeroProductPosition

public section

namespace RF.CyclicRootRoles.At22.Nearby
open MvPolynomial
open scoped BigOperators
noncomputable section

/-- A normalized pole-free critical point lifts on the original graph's
    punctured open, including the full saturated equations. -/
theorem critical_lift_saturated {h : Weight} {i : G} {m : Mark}
    (t : ℂ) (x : Vec) (ht : t ≠ 0) (wm : perturb h t m ≠ 0) (xi : x i = 1)
    (live : ∀ j, form j x ≠ 0)
    (dep : dependence (fun j => perturb h t j / form j x)) :
    ∀ p ∈ graphClosure h i m, eval (criticalLift h m t x) p = 0 := by
  let y := criticalLift h m t x
  let E := eval y
  let g := form m x / perturb h t m
  have ev_C (a : ℂ) : E (C a) = a := eval_C _
  have ev_eps : E epsVar = t := by rw [epsVar, eval_X]; rfl
  have ev_g : E gVar = g := by rw [gVar, eval_X]; rfl
  have ev_form (j : Mark) : E (movingForm j) = form j x := by
    simp [E, y, movingForm, form, position, criticalLift, map_sum, map_mul]
  have ev_weight (j : Mark) : E (movingWeight h j) = perturb h t j := by
    rw [movingWeight, map_add, map_mul, ev_C, ev_eps, ev_C]; rfl
  have ev_rec (j : Mark) : E (reciprocal j) = g * (perturb h t j / form j x) := by
    rw [reciprocal, eval_X]; rfl
  have he : IsUnit (E epsVar) := by rw [ev_eps]; exact isUnit_iff_ne_zero.mpr ht
  have hg : IsUnit (E gVar) := by
    rw [ev_g]
    exact isUnit_iff_ne_zero.mpr (div_ne_zero (live m) wm)
  change graphClosure h i m ≤ RingHom.ker E
  apply (graphClosure_le_ker_iff_of_units E h i m he hg).mpr
  apply Ideal.span_le.mpr
  intro f hf
  change E f = 0
  rcases hf with rfl | rfl | ⟨j, rfl⟩ | ⟨a, rfl⟩
  · rw [map_sub, map_one, position, eval_X]
    change x i - 1 = 0
    rw [xi, sub_self]
  · rw [map_sub, ev_rec, map_one]
    change (form m x / perturb h t m) * (perturb h t m / form m x) - 1 = 0
    rw [div_mul_div_comm, mul_comm (form m x) (perturb h t m),
      div_self (mul_ne_zero wm (live m)), sub_self]
  · rw [map_sub, map_mul, ev_form, ev_rec, map_mul, ev_g, ev_weight,
      mul_left_comm (form j x) g, mul_comm (form j x) (perturb h t j / form j x),
      div_mul_cancel₀ _ (live j), sub_self]
  rw [map_sum]
  simp only [map_mul, ev_C, ev_rec]
  have sum_eq :
      (∑ j : Mark, coefficient j a * (g * (perturb h t j / form j x))) =
        g * ∑ j : Mark, (perturb h t j / form j x) * coefficient j a := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ac_rfl
  rw [sum_eq]
  have zero : (∑ j : Mark, (perturb h t j / form j x) * coefficient j a) = 0 := dep a
  rw [zero, mul_zero]

attribute [local irreducible] labels

/-- On the nearby retained heavy-coordinate open, the exact
    charged-pencil saturated rows exclude zero common product. -/
theorem charged_graph_product_ne {h : Weight} {i : G} {m : Mark} {z : Pair} {r : Mask}
    (hr : r ∈ labels) (point : atBoundary h i m z) (read : reads z r)
    (charge : charged h) (y : MovingSlot → ℂ)
    (sat : ∀ p ∈ graphClosure h i m, eval y p = 0)
    (he : y none ≠ 0)
    (heavy : ∀ j : Mark, selected r j → y (some (some (.inr j))) ≠ 0) :
    y (some none) ≠ 0 := by
  simp only [labels, Finset.mem_filter] at hr
  have c : circuitPoint r := hr.2
  obtain ⟨u, _, _, line⟩ := c.2.2.1
  obtain ⟨b, hb⟩ := line z.1 (Literal.vanishing read)
  have scale : b * u i = 1 := (hb i).symm.trans point.1
  have normline : ∀ x : Vec, commonZero r x → ∃ a : ℂ, ∀ k : G, x k = a * z.1 k := by
    intro x hx
    obtain ⟨a, ha⟩ := line x hx
    refine ⟨x i, fun k => ?_⟩
    calc
      x k = a * u k := ha k
      _ = (a * u k) * (b * u i) := by rw [scale, mul_one]
      _ = (a * u i) * (b * u k) := by ac_rfl
      _ = x i * z.1 k := by rw [ha i, hb k]
  have rows : ∀ p ∈ graphIdeal h i m, eval y p = 0 :=
    fun p hp => sat p (Overlap.in_closure hp)
  intro g0
  have hx := position_eq_of_raw_zero_product h i m r z.1 y rows g0 heavy normline point.1
  have flat_r : flat r := fun j force => (read.1 j).mp (force z.1 (Literal.vanishing read))
  exact (outside_sum_at_ne h r z.1 y hx he read.1 c.1 flat_r c.2.1 charge)
    (sat _ (outside_sum_mem h i m r z.1 read.1))

end
end RF.CyclicRootRoles.At22.Nearby
