module

public import BHP3BucketInverse

public section

/- Conversely all four powers, over arbitrary complex unknowns,
are exactly the complexification of the rational stack. -/
namespace BHP3Rect.Stack
open Rows

variable {I : Type} [Fintype I] {χ : Phase ℂ}

theorem tested (hn : χ.val 1 ≠ 1) (A : I → I → F) (x : I × I → ℂ) :
    (∀ u : F, u ≠ 0 → Valid χ A u x) ↔
      Satisfies (fun a t => Rat.castHom ℂ (digit a t)) A x := by
  let s (i k : I) (j : I) := A i j - A k j
  let w (i k : I) (j : I) := x (i,j) - x (k,j)
  constructor
  · intro h a i k
    rw [digit_read,sub_eq_zero]
    exact (flat_iff hn (s i k) (w i k)).mp
      (fun u hu => (valid_row χ A u x).mp (h u hu) i k) a
  · intro h u hu
    apply (valid_row χ A u x).mpr
    intro i k
    have hc (a : Cut) : bucket (s i k) (w i k) a.val = bucket (s i k) (w i k) 4 := by
      have e := h a i k
      rw [digit_read,sub_eq_zero] at e
      exact e
    exact (flat_iff hn (s i k) (w i k)).mpr hc u hu

end BHP3Rect.Stack
