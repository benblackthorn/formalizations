module

public import BHP3StackCharacters

public section

/- Real and imaginary COEFFICIENTS are separated without conjugating
the unknown x. Its entries may already be arbitrary complex numbers. -/
namespace BHP3Rect.Stack
open scoped ComplexConjugate

variable {I : Type} [Fintype I] (χ : Phase ℂ) (A : I → I → F) (x : I × I → ℂ)

/-- Select the real or imaginary coordinate of a character value. -/
noncomputable def parts (χ : Phase ℂ) : Bool → F → ℝ
  | false, t => (χ.val t).re
  | true, t => (χ.val t).im

/-- Regard the selected real coordinate as a complex scalar. -/
@[expose] noncomputable def liftPart (χ : Phase ℂ) (b : Bool) (t : F) : ℂ :=
  Complex.ofRealHom (parts χ b t)

theorem restore (i k : I) :
    checkRow χ.val A x i k =
      checkRow (liftPart χ false) A x i k +
      checkRow (liftPart χ true) A x i k * Complex.I := by
  rw [checkRow,checkRow,checkRow,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let z := χ.val (A i j - A k j)
  let d := x (i,j) - x (k,j)
  change z*d = (z.re : ℂ)*d + z.im*d*Complex.I
  exact (congrArg (fun w : ℂ => w*d) (Complex.re_add_im z).symm).trans (by ring1)

theorem difference (i k : I) :
    checkRow χ.val A x i k - checkRow χ.val A x k i =
      2 * checkRow (liftPart χ false) A x i k := by
  rw [checkRow,checkRow,checkRow,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [show A k j - A i j = -(A i j - A k j) by ring1,← phase_conj]
  let z := χ.val (A i j - A k j)
  have hr : z + conj z = 2 * (z.re : ℂ) := by
    rw [Complex.re_eq_add_conj]
    ring1
  change z * (x (i,j) - x (k,j)) - conj z * (x (k,j) - x (i,j)) =
      2 * ((z.re : ℂ) * (x (i,j) - x (k,j)))
  linear_combination (x (i,j) - x (k,j)) * hr

end BHP3Rect.Stack
