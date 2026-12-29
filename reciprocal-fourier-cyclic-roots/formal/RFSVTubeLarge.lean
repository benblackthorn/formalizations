module

public import RFSVTubeJoint
public import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Splits

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube

open Polynomial Filter Topology

variable {σ : Type*}

theorem product_lower (s : Multiset ℂ) (w : ℂ) (r : ℝ)
    (hr : 0 < r) (hw : 2 * r ≤ ‖w‖) (h : ∀ y ∈ s, ‖y‖ < r) :
    r ^ s.card ≤ ‖(s.map (w - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
      have hy := h y (Multiset.mem_cons_self _ _)
      have h1 : r ≤ ‖w - y‖ := by linarith [norm_sub_norm_le w y]
      have h2 := ih (fun z hz => h z (by simp [hz]))
      rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_mul h1 h2 (pow_nonneg hr.le _) (norm_nonneg _)

theorem large_root_of_small_value (P : ℂ[X]) (hP : P.Monic)
    (w : ℂ) (r : ℝ) (hr : 0 < r) (hw : 2 * r ≤ ‖w‖)
    (hsmall : ‖P.eval w‖ < r ^ P.natDegree) :
    ∃ y, P.eval y = 0 ∧ r ≤ ‖y‖ := by
  have hs := IsAlgClosed.splits P
  by_contra hn
  have h : ∀ y ∈ P.roots, ‖y‖ < r := by
    intro y hy
    apply lt_of_not_ge
    exact fun hge => hn ⟨y, (mem_roots hP.ne_zero).mp hy, hge⟩
  rw [hs.eval_eq_prod_roots_of_monic hP, hs.natDegree_eq_card_roots] at hsmall
  exact (not_lt.mpr (product_lower P.roots w r hr hw h)) hsmall

/-- A single root at w ≠ 0 forces at least one nearby-fibre root bounded
away from zero. No continuous ordering of the roots is asserted. -/
theorem some_root_large (P : Polynomial (MvPolynomial σ ℂ)) (hP : P.Monic)
    (a : σ → ℂ) (w : ℂ) (hw : w ≠ 0) (h : P.eval₂ (MvPolynomial.eval a) w = 0) :
    ∀ᶠ z in 𝓝 a, ∃ y, P.eval₂ (MvPolynomial.eval z) y = 0 ∧ ‖w‖ / 2 ≤ ‖y‖ := by
  let r := ‖w‖ / 2
  have hr : 0 < r := half_pos (norm_pos_iff.mpr hw)
  have hwr : 2 * r ≤ ‖w‖ := by
    dsimp [r]
    linarith
  have hs : Continuous (fun z : σ → ℂ => (z, w)) := continuous_id.prodMk continuous_const
  have hc : Continuous (fun z : σ → ℂ => ‖P.eval₂ (MvPolynomial.eval z) w‖) :=
    ((joint_continuous P).comp hs).norm
  have he : ∀ᶠ z in 𝓝 a, ‖P.eval₂ (MvPolynomial.eval z) w‖ < r ^ P.natDegree := by
    have h0 : ‖P.eval₂ (MvPolynomial.eval a) w‖ < r ^ P.natDegree := by
      rw [h, norm_zero]
      exact pow_pos hr _
    exact hc.continuousAt.eventually (gt_mem_nhds h0)
  filter_upwards [he] with z hz
  rw [eval₂_eq_eval_map, ← hP.natDegree_map (MvPolynomial.eval z)] at hz
  obtain ⟨y, hy, hge⟩ := large_root_of_small_value _ (hP.map (MvPolynomial.eval z)) w r hr hwr hz
  exact ⟨y, by rw [eval₂_eq_eval_map]; exact hy, hge⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube
