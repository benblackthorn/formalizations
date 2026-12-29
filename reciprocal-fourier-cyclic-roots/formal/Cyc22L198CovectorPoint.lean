module

public import Cyc22L198CovectorLift
public import Cyc22L198CovectorPointInterface

public section

namespace RF.CyclicRootRoles.At22.Overlap
open scoped BigOperators Classical
noncomputable section
variable {h : Weight} {i : G} {m n : Mark}
variable {T : Type} [CommRing T]
variable {z : Pair} {d : ℂ}

/-- Rescale only the coefficient word of a boundary pair. -/
@[expose] def repaint (p : Pair) (a : ℂ) : Pair :=
  (p.1, fun j => a * p.2 j)

theorem rec_value (p : Pair) (j : Mark) : ev p (reciprocal j) = p.2 j := by
  rw [ev, reciprocal, MvPolynomial.eval_X]; rfl

theorem paint (p : Pair) (a : ℂ) :
    ev (repaint p a) = scale (ev p) a := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [scale_C]; simp only [ev, MvPolynomial.eval_C]
  intro v
  cases v with
  | none =>
    change ev (repaint p a) epsVar = scale (ev p) a epsVar
    rw [scale_eps]; simp only [ev, epsVar, MvPolynomial.eval_X, evaluateAt]
  | some r =>
    cases r with
    | none =>
      change ev (repaint p a) gVar = scale (ev p) a gVar
      rw [scale_g]; simp only [ev, gVar, MvPolynomial.eval_X, evaluateAt, mul_zero]
    | some j =>
      rcases j with x | k
      · change ev (repaint p a) (position x) = scale (ev p) a (position x)
        rw [scale_x]; simp only [ev, position, MvPolynomial.eval_X, evaluateAt, repaint]
      change ev (repaint p a) (reciprocal k) = scale (ev p) a (reciprocal k)
      rw [scale_c, rec_value, rec_value]; rfl

theorem reset (hd : d*z.2 n = 1) : repaint (repaint z d) (z.2 n) = z := by
  apply Prod.ext
  · rfl
  funext j
  change z.2 n * (d * z.2 j) = z.2 j
  rw [← mul_assoc, mul_comm (z.2 n) d, hd, one_mul]

theorem forward (src : atBoundary h i m z) (hd : d*z.2 n = 1) :
    atBoundary h i n (repaint z d) := by
  refine ⟨src.1, hd, ?_⟩
  have hv : d*ev z (reciprocal n) = 1 := by rwa [rec_value]
  intro u hu
  change ev (repaint z d) u = 0
  rw [paint]
  exact move_special (vanishes src) hv hu

end
end RF.CyclicRootRoles.At22.Overlap
