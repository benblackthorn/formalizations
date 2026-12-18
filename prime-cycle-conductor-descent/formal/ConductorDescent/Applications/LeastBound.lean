module

public import ConductorDescent.Applications.LeastSample
import ConductorDescent.Applications.UnitAnchor
import ConductorDescent.Applications.PowerLabels
import ConductorDescent.Applications.MotionAnchor
import ConductorDescent.Applications.EqualConductors
import ConductorDescent.Boundary.Roots

/-!
# Recentering cannot move a stationary site

Apply the unit multiplier at order 125. The new fifth-root
frame has bound twelve. Any site already carrying a fifth
root has angle zero, so cannot begin to move.
-/

public section

namespace ConductorDescent.MinimalMotion

open Motion

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {r : ℕ}

private theorem fixed_site {h : ℂ → ℝ} {w : ℝ} {M : ℕ} (hu : Rates A U M h w)
    (hw : w ≠ 0) (hz : h 1 = 0) (i : CyclicTime 29) (he : A i ^ 5 = 1) : U i = 0 := by
  have hh := hu.speed i
  rw [he, hz] at hh
  exact_mod_cast (mul_eq_zero.mp hh.symm).resolve_right hw

theorem recenter (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 29))
    (hc : rowConductor A = 125) :
    ∃ C D X Y, Frame C D X Y 5 ∧ Limited X Y 12 ∧ Active X ∧ Active Y ∧
      (∀ i, A i ^ 5 = 1 → X i = 0) ∧ (∀ i, B i ^ 5 = 1 → Y i = 0) := by
  obtain ⟨ζ, hζ, d, hd, hl, hg, hx⟩ := (UnitLift.centered hp hc).1
  have hd' : d < 25 := by omega
  obtain ⟨h, hr, he⟩ := Dilation.on_rows_at hζ
    (powers_of_labels (m := 25) hp.1.1 hp.1.2.1) hx
  obtain ⟨_, _, _, h₁, h₂, _⟩ := common_power_at_twenty_nine (a := 3) hp
  have hb : rowConductor B = 125 := h₂.trans (h₁.symm.trans hc)
  obtain ⟨X, hu⟩ := rates hζ hc hd hd' (fun z hz => he z (Finset.mem_union_left _ hz))
  obtain ⟨Y, hv⟩ := rates hζ hb hd hd' (fun z hz => he z (Finset.mem_union_right _ hz))
  have hw := nonzero_rate hζ hd hd'
  obtain ⟨C, D, hf⟩ := Motion.anchor hp hu hv hw hd hr
  have hm : Limited X Y (12 / factor d) := ⟨hu.bound, hv.bound⟩
  rw [hg] at hf hm
  exact ⟨C, D, X, Y, hf.frame (by decide), hm, hu.active, hv.active,
    fixed_site hu hw hr.fixed, fixed_site hv hw hr.fixed⟩

theorem Least.bounded (h : Least U V r) (hf : Frame A B U V 5) : r ≤ 12 := by
  let z := Boundary.root 125
  have hz : IsPrimitiveRoot z 125 := Boundary.root_primitive _ (by decide)
  obtain ⟨hp, hc, _⟩ := sample hf (h.primitive hf).active (n := 2) (by decide) hz
  obtain ⟨C, D, X, Y, hg, hl, hx, _, hu, hv⟩ := recenter hp hc
  apply h.lower hg (active_mass hx) _ hl
  refine mass_le (fun i hi => hu i ?_) (fun i hi => hv i ?_)
  · rw [vary, hi, zpow_zero, mul_one]
    exact hf.first i
  rw [vary, hi, zpow_zero, mul_one]
  exact hf.second i

end ConductorDescent.MinimalMotion
