module

public import BHP3WheelBasis


public section

/- The three-column inversion is division-free. In the notation below
s = pivot A. For column w the solution is
 s*w = c*e₀ + b*A e₀ + d*A² e₀,
where b,d are the two signed Cramer determinants. -/
namespace BHP3Rect.Wheel
open BHP3Minor.Lift

variable {K : Type*} [CommRing K] {A T : Raw K}

/-- Quadratic polynomial in the matrix `A` with prescribed scalar coefficients. -/
@[expose] def form (A : Raw K) (c b d : K) : Raw K :=
  c • (1 : Raw K) + b • A + d • (A*A)

theorem form_commutes (A : Raw K) (c b d : K) :
    A * form A c b d = form A c b d * A := by
  simp only [form, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]

/-- Cramer numerator for the linear coefficient in the first-column expansion. -/
def coeffA (A : Raw K) (w : Fin 3 → K) : K :=
  w 1 * (A*A) 2 0 - w 2 * (A*A) 1 0

/-- Cramer numerator for the quadratic coefficient in the first-column expansion. -/
def coeffAA (A : Raw K) (w : Fin 3 → K) : K :=
  A 1 0 * w 2 - A 2 0 * w 1

/-- Cramer numerator for the constant coefficient after eliminating the other terms. -/
def coeffI (A : Raw K) (w : Fin 3 → K) : K :=
  pivot A * w 0 - coeffA A w * A 0 0 - coeffAA A w * (A*A) 0 0

theorem solve_first (A : Raw K) (w : Fin 3 → K) (i : Fin 3) :
    form A (coeffI A w) (coeffA A w) (coeffAA A w) i 0 = pivot A * w i := by
  fin_cases i <;>
    simp [form, coeffI, coeffA, coeffAA, pivot] <;> ring1

private theorem blank_column (ha : A*T = T*A) (hz : ∀ i, T i 0 = 0) (i : Fin 3) :
    T i 1 * A 1 0 + T i 2 * A 2 0 = 0 := by
  have h : (T*A) i 0 = 0 := by
    rw [← ha, Matrix.mul_apply]
    simp [hz]
  rw [Matrix.mul_apply, Fin.sum_univ_three, hz i, zero_mul, zero_add] at h
  exact h

theorem determined [IsDomain K] (ha : A*T = T*A)
    (hs : pivot A ≠ 0) (hz : ∀ i, T i 0 = 0) : T = 0 := by
  have ha₂ : (A*A)*T = T*(A*A) := by
    rw [Matrix.mul_assoc, ha, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  apply Matrix.ext
  intro i j
  have h₁ := blank_column ha hz i
  have h₂ := blank_column ha₂ hz i
  have g : T i 1 * pivot A = 0 := by
    unfold pivot
    linear_combination (A*A) 2 0 * h₁ - A 2 0 * h₂
  have k : T i 2 * pivot A = 0 := by
    unfold pivot
    linear_combination A 1 0 * h₂ - (A*A) 1 0 * h₁
  change T i j = 0
  fin_cases j
  · exact hz i
  · exact (mul_eq_zero.mp g).resolve_right hs
  · exact (mul_eq_zero.mp k).resolve_right hs

theorem span_three [IsDomain K] (ha : A*T = T*A) (hs : pivot A ≠ 0) :
    ∃ c b d : K, pivot A • T = form A c b d := by
  let w : Fin 3 → K := fun i => T i 0
  refine ⟨coeffI A w,coeffA A w,coeffAA A w,?_⟩
  apply sub_eq_zero.mp
  refine determined (A := A) ?_ hs ?_
  · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ha,
      form_commutes]
  · intro i
    change pivot A * w i - form A (coeffI A w) (coeffA A w) (coeffAA A w) i 0 = 0
    rw [solve_first, sub_self]

end BHP3Rect.Wheel
