module

public import ConductorDescent.Statements.CycleTerms

/-!
# Root alphabets and independent phases

A phase is a letter with its membership proof. Multiplying one row by that
letter preserves the alphabet. The inverse phase recovers the row.
-/

public section

namespace ConductorDescent.Boundary

universe u

variable {G : Type u}

/-- Membership in the alphabet `μₖ`. -/
abbrev IsLetter (k : ℕ) (z : ℂ) : Prop := z ∈ roots k

theorem root_primitive (k : ℕ) (hk : k ≠ 0) : IsPrimitiveRoot (root k) k :=
  Complex.isPrimitiveRoot_exp k hk

theorem letter_ne_zero {k : ℕ} (hk : k ≠ 0) {z : ℂ} (hz : IsLetter k z) : z ≠ 0 := by
  rintro rfl
  simp [IsLetter, roots, zero_pow hk] at hz

/-- On every positive-order alphabet, conjugation is inversion. -/
theorem star_eq_inv {k : ℕ} (hk : k ≠ 0) {z : ℂ} (hz : IsLetter k z) : star z = z⁻¹ :=
  (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hz hk)).symm

/-- Divisibility of the orders gives inclusion of the alphabets. -/
theorem letter_of_dvd {p k : ℕ} (h : p ∣ k) {a : ℂ} (ha : IsLetter p a) : IsLetter k a := by
  obtain ⟨j, rfl⟩ := h
  change a ^ (p * j) = 1
  rw [pow_mul, ha, one_pow]

theorem letter_pow {k j : ℕ} {a : ℂ} (h : IsLetter k a) : IsLetter k (a ^ j) := by
  change (a ^ j) ^ k = 1
  rw [pow_right_comm, h, one_pow]

theorem letter_product_star {k : ℕ} {a b : ℂ} (h : IsLetter k a) (g : IsLetter k b) :
    IsLetter k (a * star b) := by
  change (a * star b) ^ k = 1
  rw [mul_pow, ← star_pow, h, g, star_one, one_mul]

/-- A multiplier drawn from `μₖ`. -/
abbrev Phase (k : ℕ) := ↥(roots k)

/-- The inverse multiplier remains in the same alphabet. -/
@[expose]
noncomputable def invPhase {k : ℕ} (a : Phase k) : Phase k :=
  ⟨a.val⁻¹, by
    change (a.val⁻¹) ^ k = 1
    rw [inv_pow, a.2, inv_one]⟩

/-- Multiplication by a letter preserves the alphabet. -/
theorem phase_row {k : ℕ} (u : ℂ) (hu : IsLetter k u) (A : G → ℂ) (h : IsRow k A) :
    IsRow k (phase u A) := by
  intro i
  change (u * A i) ^ k = 1
  rw [mul_pow, hu, h, mul_one]

/-- Inverting an alphabet multiplier undoes the phase entry by entry. -/
theorem undo_phase {k : ℕ} (hk : k ≠ 0) {a : ℂ} (ha : IsLetter k a) (A : G → ℂ) :
    phase a⁻¹ (phase a A) = A := by
  funext i
  exact inv_mul_cancel_left₀ (letter_ne_zero hk ha) (A i)

theorem rowSum_phase [Fintype G] (u : ℂ) (A : G → ℂ) :
    rowSum (phase u A) = u * rowSum A := (Finset.mul_sum _ _ _).symm

/-- A prescribed nonzero sum fixes the phase. Here the prescribed sum is `-1`. -/
theorem phase_unique [Fintype G] (A : G → ℂ) {u v : ℂ}
    (hu : rowSum (phase u A) = -1) (hv : rowSum (phase v A) = -1) : u = v := by
  rw [rowSum_phase] at hu hv
  have hne : rowSum A ≠ 0 := fun h => by simp [h] at hu
  exact mul_right_cancel₀ hne (hu.trans hv.symm)

variable [Group G] [Fintype G]

/-- The off-identity right-lag equalities from the definition of a Legendre pair. -/
@[expose]
def LagEquations (A B : G → ℂ) : Prop :=
  ∀ s : G, s ≠ 1 → autocorrelation A s + autocorrelation B s = -2

theorem swap_lags {A B : G → ℂ} (h : LagEquations A B) : LagEquations B A := by
  intro s hs
  simpa only [add_comm] using h s hs

end ConductorDescent.Boundary
