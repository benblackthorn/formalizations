module

public import BHT11PrimeMarkSpace

public section

noncomputable section

namespace BHMain.Exceptional
open BHT11Prime.MarkCut
open scoped ComplexConjugate BigOperators

variable {I K : Type} [Fintype I] [Field K]

/-- Linear subspace cut out by the ordered phase equations over the given field. -/
@[expose] def space (σ : K →+* ℂ) (H : Matrix I I ℂ) :
    Submodule K (Matrix I I K) where
  carrier := {X | Ordered σ H X}
  zero_mem' := by
    intro i t _
    simp
  add_mem' := by
    intro X Y hX hY i t ne
    change Ordered σ H X at hX
    change Ordered σ H Y at hY
    calc
      _ = (∑ j, H i j * conj (H t j) * (σ (X i j) - σ (X t j))) +
          (∑ j, H i j * conj (H t j) * (σ (Y i j) - σ (Y t j))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Matrix.add_apply, map_add]
        ring
      _ = 0 := by rw [hX i t ne, hY i t ne, add_zero]
  smul_mem' := by
    intro c X hX i t ne
    change Ordered σ H X at hX
    calc
      _ = σ c * (∑ j, H i j * conj (H t j) * (σ (X i j) - σ (X t j))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
        ring
      _ = 0 := by rw [hX i t ne, mul_zero]

/-- Dimension left when row `a` and column `b` have zero velocity. -/
@[expose] def held (σ : K →+* ℂ) (H : Matrix I I ℂ) (a b : I) : ℕ :=
  Module.finrank K ↥(marked (space σ H) a b)

/-- Rephase `H` by multiplying its rows and columns independently. -/
@[expose] def gauge (H : Matrix I I ℂ) (r c : I → ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => r i * H i j * c j

omit [Fintype I] in
theorem phase_row (H : Matrix I I ℂ) {r c : I → ℂ}
    (hc : ∀ j, c j * conj (c j) = 1) (i t j : I) :
    gauge H r c i j * conj (gauge H r c t j) =
      r i * conj (r t) * (H i j * conj (H t j)) := by
  calc
    _ = (r i * conj (r t) * (H i j * conj (H t j))) * (c j * conj (c j)) := by
      simp only [gauge, Matrix.of_apply, map_mul]
      ring
    _ = _ := by rw [hc, mul_one]

theorem gauge_space (σ : K →+* ℂ) (H : Matrix I I ℂ) {r c : I → ℂ}
    (hr : ∀ i, r i * conj (r i) = 1) (hc : ∀ j, c j * conj (c j) = 1) :
    space σ (gauge H r c) = space σ H := by
  apply Submodule.ext
  intro X
  change Ordered σ (gauge H r c) X ↔ Ordered σ H X
  have fac (i t : I) :
      (∑ j, gauge H r c i j * conj (gauge H r c t j) * (σ (X i j) - σ (X t j))) =
      r i * conj (r t) * (∑ j, H i j * conj (H t j) * (σ (X i j) - σ (X t j))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [phase_row H hc, mul_assoc]
  constructor
  · intro h i t ne
    have e := h i t ne
    rw [fac] at e
    have ri : r i ≠ 0 := by intro bad; simpa [bad] using hr i
    have rt : conj (r t) ≠ 0 := by intro bad; simpa [bad] using hr t
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero ri rt)
  · intro h i t ne
    rw [fac, h i t ne, mul_zero]

end BHMain.Exceptional
