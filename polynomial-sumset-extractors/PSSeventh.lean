module

public import PolynomialSums
public import ApproximateDuality
import PSCubicProofs
import PSSeventhBias
import PSSeventhCut
import PSSeventhDegree
import PSSeventhFixed
import PSSeventhLift
import PSSeventhRadical
import PSSeventhRank
import PSSeventhSpan

/-! The explicit cubic resists splitting even after a low-rank change. -/

public section
namespace PolynomialSums

open Seventh

/-- The full rank margin survives because we apply duality to the corrected table. -/
theorem seventh_of_duality (h : ApproximateDuality.duality) : SeventhPower := by
  obtain ⟨C, hC, bound⟩ := corrected_bias_of_duality h
  refine ⟨C, hC, ?_⟩
  intro n K _ _ e T hT
  obtain ⟨f, hf⟩ := degree_three e T
  have deriv : DerivativeBound (eval f) := by
    rw [show eval f = _ from funext hf]
    exact derivative_bound (seventh_radical e T hT)
  refine ⟨f, hf, ?_⟩
  intro l r hl hln hr H hH
  have hn := no_split f (span_bound hl hln) deriv hr H hH
  exact ⟨hn, fun k b hlk hkn hb hs =>
    bound n k l b r (by omega) hlk hkn hb (by omega) hs f H hH hn⟩

/-- A rank correction splits each component one level below the resistance
guarantee. For the invariant component this includes dimension four. -/
theorem seventh_boundary_of_ceiling (h : CubicCeiling) : SeventhBoundary := by
  intro n l hn hl K _ _ e
  -- The derivative is affine on U, so separating off w saves two rank coordinates.
  have solve (T : K →ₗ[F] F) (w : V n) (U : Submodule F (V n))
      (hw : w ≠ 0) (hU : Module.finrank F U = l) (hm : w ∈ U)
      (ha : ∀ u ∈ U, ∀ x ∈ U, second (fun y => T ((e y) ^ 7)) w u x =
        second (fun y => T ((e y) ^ 7)) w u 0) :
      ∃ H : V n → V n → F, TableRankAtMost (2 * l - 2) H ∧
        Splits l (fun x y => T ((e (x + y)) ^ 7) + H x y) := by
    obtain ⟨f, hf⟩ := degree_three e T
    have he : eval f = fun y => T ((e y) ^ 7) := funext hf
    simp only [← hf]
    apply split_of_affine h f U hU w hw hm
    rw [he]
    exact ha
  constructor
  · intro h7 T hT
    obtain ⟨w, U, hw, hU, hm, ha⟩ := component_section h7 hl e hT
    exact solve T w U hw hU hm ha
  · intro hd
    obtain ⟨⟨T, hT, hs⟩, R, hR, hw, hr⟩ := fixed_points e hd
    obtain ⟨B, ha, hz, hp⟩ := trace_polar e T hs
    obtain ⟨U, hU, hm, hsec⟩ := affine_section (l := l) (r := 4) (n := n)
      (by omega) (by omega) _ _ R hR hw B ha (fun u hu => hz u (hr u hu)) hp
    exact ⟨T, hT, hs, solve T _ U (e.symm.map_ne_zero_iff.mpr one_ne_zero) hU hm hsec⟩

end PolynomialSums
