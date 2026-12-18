module

public import ConductorDescent.Interval.Small.Eleven.Powers

/-!
# Positivity for arbitrary complex test vectors
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {n : ℕ} {W : G → ℂ}


variable {I : Type*} [Fintype I]

/-- Squared norm of the test vector, written as a complex sum. -/
@[expose]
noncomputable def square (f : G → ℂ) : ℂ := ∑ x, f x * star (f x)

/-- Quadratic form with matrix entry W at the right lag from x to y. -/
@[expose]
noncomputable def form (W f : G → ℂ) : ℂ :=
  ∑ x, ∑ y, f x * star (f y) * W (x⁻¹*y)

/-- The real part of 24 times the squared norm plus 11 times the form is always nonnegative. -/
@[expose]
def Positive (W : G → ℂ) : Prop :=
  ∀ f, 0 ≤ 24 * (square f).re + 11 * (form W f).re

omit [Group G] in
theorem square_nonneg (f : G → ℂ) : 0 ≤ (square f).re := by
  rw [square,Complex.re_sum]
  apply sum_nonneg
  intro x _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

omit [Group G] in
theorem sum_vectors (f : G → ℂ) (E : G → I → ℂ) :
    (∑ x, ∑ y, f x * star (f y) * ∑ i, E x i * star (E y i)) =
      square (fun i => ∑ x, f x * E x i) := by
  simp only [mul_sum]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  rw [sum_comm,square]
  apply sum_congr rfl
  intro i _
  rw [star_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [star_mul]
  ring

/-- Right translate of A with a fixed extra entry equal to one. -/
noncomputable def marked (A : G → ℂ) (x : G) : Option G → ℂ
  | none => 1
  | some z => A (z*x)

theorem shifted (A : G → ℂ) (x y : G) :
    (∑ i, marked A x i * star (marked A y i)) = 1 + autocorrelation A (x⁻¹*y) := by
  rw [Fintype.sum_option,autocorrelation]
  simp only [marked,star_one,one_mul]
  apply congrArg (fun z : ℂ => 1 + z)
  simpa only [Equiv.coe_mulRight,mul_assoc,mul_inv_cancel_left] using
    Equiv.sum_comp (Equiv.mulRight x) (fun z => A z * star (A (z*(x⁻¹*y))))

theorem auto_nonneg (A f : G → ℂ) :
    0 ≤ (form (fun t => 1 + autocorrelation A t) f).re := by
  unfold form
  simp_rw [← shifted]
  rw [sum_vectors]
  exact square_nonneg _

theorem diag (hk : k ≠ 0) (row : IsRow k A) :
    autocorrelation A 1 = Fintype.card G := by
  have he (x : G) : A x * star (A x) = 1 := by
    rw [star_eq_inv hk (row x),mul_inv_cancel₀ (letter_ne_zero hk (row x))]
  simp only [autocorrelation,mul_one,he,sum_const,card_univ,nsmul_eq_mul,mul_one]

end ConductorDescent.Interval.Small.ElevenSites
