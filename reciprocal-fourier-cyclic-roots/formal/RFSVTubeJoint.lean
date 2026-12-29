module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.Algebra.MvPolynomial

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube

open Polynomial Filter Topology

variable {σ : Type*}

theorem joint_continuous (P : Polynomial (MvPolynomial σ ℂ)) :
    Continuous (fun q : (σ → ℂ) × ℂ => P.eval₂ (MvPolynomial.eval q.1) q.2) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
      simp only [Polynomial.eval₂_add]
      exact hp.add hq
  | monomial n c =>
      simp only [Polynomial.eval₂_monomial]
      exact ((MvPolynomial.continuous_eval c).comp continuous_fst).mul (continuous_snd.pow n)

/-- Compact control on the second variable is enough; the parameter space
does not need to be locally compact. -/
theorem eventually_avoids (P : Polynomial (MvPolynomial σ ℂ)) (a : σ → ℂ)
    (D : Set ℂ) (hc : IsCompact D)
    (h : ∀ y ∈ D, P.eval₂ (MvPolynomial.eval a) y ≠ 0) :
    ∀ᶠ z in 𝓝 a, ∀ y ∈ D, P.eval₂ (MvPolynomial.eval z) y ≠ 0 := by
  let U := {q : (σ → ℂ) × ℂ | P.eval₂ (MvPolynomial.eval q.1) q.2 ≠ 0}
  have hu : IsOpen U := isOpen_ne_fun (joint_continuous P) continuous_const
  have hsub : ({a} : Set (σ → ℂ)) ×ˢ D ⊆ U := by
    rintro ⟨z, y⟩ ⟨hz, hy⟩
    have e : z = a := hz
    subst z
    exact h y hy
  obtain ⟨V, W, hv, _, ha, hd, hs⟩ :=
    generalized_tube_lemma isCompact_singleton hc hu hsub
  filter_upwards [hv.mem_nhds (ha (Set.mem_singleton a))] with z hz
  exact fun y hy => hs (show (z, y) ∈ V ×ˢ W from ⟨hz, hd hy⟩)

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube
