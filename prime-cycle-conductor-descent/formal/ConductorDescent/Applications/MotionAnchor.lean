module

public import ConductorDescent.Applications.MotionAngles
import ConductorDescent.Applications.CenteredLift
import ConductorDescent.Applications.EqualConductors
import ConductorDescent.Applications.ReducedAngles
import ConductorDescent.Applications.MovingPairs
import ConductorDescent.Applications.PowerLabels
import ConductorDescent.Applications.JointRows

/-!
# Two possible anchor alphabets

Specializing the tilted pair gives an anchor of order dividing
five times the common factor. The factor is either one or five.
In the second case the absolute heights are at most two.
-/

public section

namespace ConductorDescent.Motion

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {ζ : ℂ}
    {h : ℂ → ℝ} {w : ℝ} {d M : ℕ}

private theorem shift (hr : Rates A U M h w) (hw : w ≠ 0) (t : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    tiltRow 5 h (t + z.arg / w) A = vary (tiltRow 5 h t A) U z := by
  funext i
  have he : (z.arg / w) * h (A i ^ 5) = U i * z.arg := by
    rw [hr.speed, mul_left_comm, div_mul_cancel₀ _ hw]
  simp only [tiltRow, tilt, vary, add_mul, turn_add, he, ← turn_zpow, turn_arg hz, mul_assoc]

theorem anchor (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 29))
    (ha : Rates A U M h w) (hb : Rates B V M h w) (hw : w ≠ 0) (hd : 0 < d)
    (hr : RowAngles (labels A) (labels B) d h) :
    ∃ X Y, Family X Y U V (5 * factor d) := by
  have hs := split_of_normalized (n := 2) (r := 6) (by simp [CyclicTime, ZMod.card]) hp
  have hj := joint_alphabet.mpr ⟨hp.1.1, hp.1.2.1⟩
  obtain ⟨t, ht⟩ := specialize_angle hr.recover hd 125 (by decide : 0 < 5)
  have he : IsRow (5 * factor d) (tiltRow 5 h t (jointRow A B)) :=
    fun i => ht _ (hs.joint_norm i) (hj i) (joint_label A B i)
  rw [← joint_tilt, joint_alphabet] at he
  refine ⟨_, _, he.1, he.2, fun z hz => ?_⟩
  rw [← shift ha hw t hz, ← shift hb hw t hz]
  exact hs.move hr _

theorem mobile_of_exact (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 29))
    (hc : rowConductor A = 125) : Mobile 5 12 ∨ Mobile 25 2 := by
  obtain ⟨ζ, hζ, hf⟩ := centered_lift_at_125 hp hc
  obtain ⟨d, hd, hl, h, hr, he⟩ := Dilation.on_rows_centered hζ
    (powers_of_labels (m := 25) hp.1.1 hp.1.2.1) hf
  obtain ⟨_, _, _, h₁, h₂, _⟩ := common_power_at_twenty_nine (a := 3) hp
  have hb : rowConductor B = 125 := h₂.trans (h₁.symm.trans hc)
  obtain ⟨_, hu⟩ := rates hζ hc hd hl (fun x hx => he x (Finset.mem_union_left _ hx))
  obtain ⟨_, hv⟩ := rates hζ hb hd hl (fun x hx => he x (Finset.mem_union_right _ hx))
  obtain ⟨X, Y, hf⟩ := anchor hp hu hv (nonzero_rate hζ hd hl) hd hr
  have hm : Mobile (5 * factor d) (12 / factor d) :=
    ⟨X, Y, _, _, hf, ⟨hu.bound, hv.bound⟩, hu.active, hv.active⟩
  rcases (digit_shape hd hl (by decide : 0 < 25)).1 with hf | hf
  · rw [hf] at hm
    exact Or.inl hm
  rw [hf] at hm
  exact Or.inr hm

end ConductorDescent.Motion
