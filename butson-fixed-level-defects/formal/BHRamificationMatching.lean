module

public import BHRamificationLiftStatement

import BHRamificationReciprocal
import BHRamificationRegular
import BHRamificationPhases
import BHRamificationLabels

public section

noncomputable section

namespace BHRamification

open BHWholeGerm (Point)
open Filter
open scoped Topology

private theorem moving_side {Z : Point → Quad} {u : Point → ℂ} {x : Triple}
    (h : AnalyticAt ℝ Z 0) (a : Torus (Z 0)) (e : AnalyticAt ℝ u 0)
    (t : SideTests (Z 0) (u 0) x) (b : UnitBlock (side (Z 0) x)) :
    ∃ X : Point → Triple, X 0 = x ∧ AnalyticBlock (fun v => side (Z v) (X v)) ∧
      ∀ᶠ v in 𝓝 0, SideRegular (Z v) (u v) (X v) := by
  obtain ⟨X,hx,k,roots⟩ := local_labels h e t
  rw [← hx] at t b
  exact ⟨X,hx,analytic_side h a k t.2.2.2.2.2.1,regular_near h a k t b roots⟩

private theorem vertical_seed (h : seedTests) : vertical z0 w0 = -w0 := by
  rw [vertical, (horizontal h).1, (transposed h).1, sub_self, mul_zero, sub_zero]
  ring

/-- Match the vertical product before choosing simple cubic roots. The two
labellings keep precisely the block order of the framed seed. -/
theorem matched (h : seedTests) {θ : Point → ℝ} (l : Lift θ) :
    let Z (v : Point) := phases v (θ v)
    let u (v : Point) := productRoot (Z v) (v 3)
    ∃ X P : Point → Triple, X 0 = x0 ∧ P 0 = p0 ∧
      AnalyticAt ℝ (fun v => assemble (Z v) (X v) (P v)) 0 ∧
      ∀ᶠ v in 𝓝 0, (corner (Z v)).det ≠ 0 ∧ SideRegular (Z v) (u v) (X v) ∧
        SideRegular (tr (Z v)) (vertical (Z v) (u v)) (P v) := by
  let Z (v : Point) := phases v (θ v)
  let u (v : Point) := productRoot (Z v) (v 3)
  let m (v : Point) := vertical (Z v) (u v)
  have e : Z 0 = z0 := by unfold Z; rw [l.1, phases_zero]
  have eu : u 0 = w0 := by unfold u; rw [e, Pi.zero_apply, product_at_seed h]
  have em : m 0 = -w0 := by unfold m; rw [e, eu, vertical_seed h]
  have az : AnalyticAt ℝ Z 0 := analytic_phases analyticAt_id l.2.1
  have atz : AnalyticAt ℝ (tr ∘ Z) 0 := analytic_tr.comp az
  have au : AnalyticAt ℝ u 0 :=
    ((analytic_w h).comp_of_eq az e).mul (analytic_turn (axis 3))
  have hz : Torus (Z 0) := torus_phases _ _
  have hs : SideTests (Z 0) (u 0) x0 := by rw [e,eu]; exact horizontal h
  have vs : SideTests (tr (Z 0)) (m 0) p0 := by rw [e,em]; exact transposed h
  have am : AnalyticAt ℝ m 0 := analytic_vertical az au hz hs.2.2.1 hs.2.2.2.1 vs.2.2.2.1
  obtain ⟨X,hx,b,r⟩ := moving_side az hz au hs (by rw [e]; exact unit_horizontal h)
  obtain ⟨P,hp,c,s⟩ := moving_side atz hz.transpose am vs
    (by change UnitBlock (side (tr (Z 0)) p0); rw [e]; exact unit_vertical h)
  have E := analytic_corner az
  have de : (corner (Z 0)).det ≠ 0 := by rw [e]; exact h.2.2.2.1
  refine ⟨X,P,hx,hp,analytic_assemble E b c (by rw [hx]; exact hs.2.2.2.2.2.2),?_⟩
  filter_upwards [E.det.continuousAt.eventually_ne de, r, s] with v ne hv kv
  exact ⟨ne,hv,kv⟩

end BHRamification
end
