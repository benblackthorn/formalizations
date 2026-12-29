module

public import BHP8PeakFold

public section

/- A finite separated polynomial class. No approximation or density
   theorem is needed for the signed affine trace kernels. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Spin

open BHP8.Peak (base pair second opposite)

/-- A product of powers of the two complementary angular coordinates with real coefficient. -/
@[expose] def term (a : ℝ) (i j : ℕ) (s t : ℝ) := (a * base s ^ i) * base t ^ j

/-- Finite sums of monomials in the two complementary rotation coordinates. -/
inductive Separated : (ℝ → ℝ → ℝ) → Prop
  | single (a : ℝ) (i j : ℕ) : Separated (term a i j)
  | add {f g : ℝ → ℝ → ℝ} (hf : Separated f) (hg : Separated g) :
      Separated (fun s t => f s t + g s t)

namespace Separated

variable {f g : ℝ → ℝ → ℝ}

theorem left (a : ℝ) (i j : ℕ) (hg : Separated g) :
    Separated (fun s t => term a i j s t * g s t) := by
  induction hg with
  | single b k l =>
    have h : (fun s t => term a i j s t * term b k l s t) =
        term (a*b) (i+k) (j+l) := by
      funext s t
      unfold term
      rw [pow_add, pow_add]
      ring
    rw [h]
    exact single _ _ _
  | add _ _ u v =>
    simp only [mul_add]
    exact add u v

theorem mul (hf : Separated f) (hg : Separated g) :
    Separated (fun s t => f s t * g s t) := by
  induction hf with
  | single a i j => exact left a i j hg
  | add _ _ u v =>
    simp only [add_mul]
    exact add u v

theorem pow (hf : Separated f) (n : ℕ) : Separated (fun s t => f s t ^ n) := by
  induction n with
  | zero =>
    have z : (fun s t => f s t ^ 0) = term 1 0 0 := by funext s t; simp [term]
    rw [z]
    exact single 1 0 0
  | succ n ih =>
    simp only [pow_succ]
    exact mul ih hf

theorem affine (a b c : ℝ) :
    Separated (fun s t => a + b * base s + c * base t) := by
  simpa [term] using add (add (single a 0 0) (single b 1 0)) (single c 0 1)

theorem kernel (k : Fin 4) : Separated (spinKernel k) := by
  have eq : ∃ a b c : ℝ, spinKernel k = fun s t => a + b * base s + c * base t := by
    by_cases h : k = 0
    · refine ⟨1/3, 1/3, 1/3, ?_⟩
      funext s t
      simp only [spinKernel, ite_eq_left h, pair, base]
      ring
    by_cases e : k = 2
    · refine ⟨1/9, 1/3, 1/3, ?_⟩
      funext s t
      simp only [spinKernel, ite_eq_right h, ite_eq_left e, second, base]
      ring
    · refine ⟨5/18, 1/3, -1/3, ?_⟩
      funext s t
      simp only [spinKernel, ite_eq_right h, ite_eq_right e, opposite, base]
      ring
  obtain ⟨a,b,c,h⟩ := eq
  rw [h]
  exact affine a b c

end Separated
end Butson.EightMoment.PeakBridge.Spin
end
