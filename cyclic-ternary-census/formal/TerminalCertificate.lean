module

public import TerminalStatement
public import TerminalChecks
public import QuotientCharacters
import Mathlib.Tactic.NormNum.Prime

public section

namespace Census

private def component (e : ZMod Terminal.P) : Terminal.Coordinates →+ ZMod Terminal.P where
  toFun q := q.1 + q.2 * e
  map_zero' := by simp
  map_add' x y := by simp; ring

private theorem forwardWeights : ∀ (j : ZMod 47) (c : ZMod 3),
    component 68127 (Terminal.weight j c) =
      (68127 : ZMod Terminal.P) ^ c.val * (102946 : ZMod Terminal.P) ^ j.val := by
  decide +kernel

private theorem inverseWeights : ∀ (j : ZMod 47) (c : ZMod 3),
    component (68127 : ZMod Terminal.P)⁻¹ (Terminal.weight j c) =
      (68127 : ZMod Terminal.P)⁻¹ ^ c.val * (102946 : ZMod Terminal.P)⁻¹ ^ j.val := by
  decide +kernel

private theorem componentProduct (v : Terminal.Coordinates) :
    component 68127 v * component (68127 : ZMod Terminal.P)⁻¹ v =
      (Terminal.liftCoords v).norm := by
  let e : ZMod Terminal.P := 68127
  have hs : e + e⁻¹ = -1 := by decide +kernel
  have hp : e * e⁻¹ = 1 := by decide +kernel
  let a : ZMod Terminal.P := v.1
  let b : ZMod Terminal.P := v.2
  change (a + b*e) * (a + b*e⁻¹) = _
  calc
    _ = a*a + a*b*(e + e⁻¹) + b*b*(e*e⁻¹) := by ring
    _ = _ := by
      rw [hs, hp]
      simp [QuadraticAlgebra.norm_def, Terminal.liftCoords, a, b]

private theorem terminalPower_eq (w : Word 47) :
    terminalPower w = fieldPower w Terminal.root := by
  let sums := ∑ j : ZMod 47, Terminal.weight j (w j)
  have h₁ : component 68127 sums = characterSum w 68127 102946 := by
    dsimp only [sums, characterSum]
    rw [map_sum]
    simp_rw [forwardWeights]
  have h₂ : component (68127 : ZMod Terminal.P)⁻¹ sums =
      characterSum w (68127 : ZMod Terminal.P)⁻¹ (102946 : ZMod Terminal.P)⁻¹ := by
    dsimp only [sums, characterSum]
    rw [map_sum]
    simp_rw [inverseWeights]
  calc
    terminalPower w = component 68127 sums * component (68127 : ZMod Terminal.P)⁻¹ sums := by
      rw [h₁, h₂]; rfl
    _ = (Terminal.liftCoords sums).norm := componentProduct sums
    _ = fieldPower w Terminal.root := Terminal.power_eq w

private theorem character_rejects (q : ℕ × ℕ) (h : Terminal.checkPair q.1 q.2 = true)
    (u : ZMod 47) (hu : u ≠ 0) :
    fieldPower (digits (n := 47) q.1) Terminal.root +
      fieldPower (Terminal.dilate (digits q.2) u) Terminal.root ≠ 96 := by
  have hn : u.val ≠ 0 := by simpa only [ne_eq, ZMod.val_eq_zero] using hu
  have hb := ZMod.val_lt u
  have hi : u.val - 1 ∈ List.range 46 := List.mem_range.mpr (by omega)
  have id : ((u.val - 1 + 1 : ℕ) : ZMod 47) = u := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ u.val), ZMod.natCast_zmod_val]
  unfold Terminal.checkPair at h
  have hval := List.all_eq_true.mp h _ hi
  simpa only [id, bne_iff_ne, Terminal.power_eq] using hval

theorem terminalCharacter : TerminalCharacter := by
  have h₁ : Terminal.root ^ 47 = 1 := by decide +kernel
  have h₂ : Terminal.root * star Terminal.root = 1 := by decide +kernel
  have h₃ : (∑ j : ZMod 47, Terminal.root ^ j.val) = 0 := by decide +kernel
  refine ⟨by norm_num1, by decide +kernel, Terminal.distinctPairs, ?_⟩
  intro q hq u hu
  have hq' := character_rejects q (List.all_eq_true.mp Terminal.catalogue_checked q hq) u hu
  refine ⟨?_, fun hp => hq' ?_⟩
  · change terminalPower (digits (n := 47) q.1) +
        terminalPower (Terminal.dilate (digits q.2) u) ≠ 96
    rw [terminalPower_eq, terminalPower_eq]
    exact hq'
  exact pair_fieldPower _ _ Terminal.root hp h₁ h₂ h₃

end Census
