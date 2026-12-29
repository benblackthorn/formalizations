module

public import BHP6DitaEdges
public import BHP6DitaGrid

public section

noncomputable section

namespace BHP6.Dita
open Complex Site
open Skew (Coord Edge effect assemble)
open scoped ComplexConjugate

/-- Imaginary triangle sum in the ten skew coordinates at imaginary parameter `h`. -/
def traceImag (h : ℝ) (w : Coord → ℝ) : Edge → ℝ
  | .Uo p => -2*h*(w .r + Skew.sign ℝ p * w .n)
  | .Vo q => -2*h*(w .r + Skew.sign ℝ q * w .m)
  | .so => 0
  | .uu => 0
  | .vv => 0
  | .Us p => 2*h*(w .r + Skew.sign ℝ p * (w .n + w .v))
  | .Vs q => -2*h*(-w .r + Skew.sign ℝ q * (w .u - w .m))
  | .UV p q => -h*(Skew.sign ℝ p * Skew.sign ℝ q * (w .a - w .b) +
      Skew.sign ℝ q * w .u - Skew.sign ℝ p * w .v)

theorem expand {c : ℂ} (hc : c * conj c = 1) (w : Coord → ℝ) (e : Edge) :
    (triangle c (skewGrid w) (ends e).1 (ends e).2).re = effect c.re w e ∧
    (triangle c (skewGrid w) (ends e).1 (ends e).2).im = traceImag c.im w e := by
  have hc' : conj c * c = 1 := (mul_comm _ _).trans hc
  cases e <;> repeat' (rename_i b; cases b)
  all_goals
    simp only [ends, U, V, triangle, sum_site, S,
      skewGrid, Matrix.of_apply, six, neg_mul, mul_neg, neg_neg, mul_one, one_mul,
      mul_zero, zero_mul, zero_add, add_zero, hc, hc']
    constructor <;>
      simp [effect, traceImag, Skew.sign, Complex.mul_re, Complex.mul_im]
  all_goals ring_nf
  all_goals simp

theorem imaginary (g h : ℝ) (z : Fin 4 → ℝ) (e : Edge) :
    2 * symGrid h z (ends e).1 (ends e).2 = traceImag h (assemble g z) e := by
  cases e <;> repeat' (rename_i b; cases b)
  all_goals simp [ends, U, V, symGrid, six, traceImag, assemble, Skew.sign]
  all_goals ring

theorem tests_iff {c : ℂ} (hc : c * conj c = 1) (p : Vel) (w : Coord → ℝ) :
    (∀ e : Edge, tests c p (skewGrid w) (ends e).1 (ends e).2) ↔
    (w ∈ LinearMap.ker (Skew.equations c.re) ∧
      ∀ e : Edge, 2 * p (ends e).1 (ends e).2 = traceImag c.im w e) := by
  constructor
  · intro H
    constructor
    · change effect c.re w = 0
      funext e
      exact (expand hc w e).1.symm.trans (H e).1
    · intro e
      exact (H e).2.trans (expand hc w e).2
  · rintro ⟨H, G⟩ e
    change effect c.re w = 0 at H
    exact ⟨(expand hc w e).1.trans (congrFun H e), (G e).trans (expand hc w e).2.symm⟩

end BHP6.Dita
