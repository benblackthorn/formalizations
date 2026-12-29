module

public import BHMainExceptionalSpaces

public section

noncomputable section

namespace BHMain.Pattern
open scoped BigOperators ComplexConjugate

variable {I : Type} [Fintype I]

/-- Each frequency of a row difference gives a separate zero sum. -/
@[expose] def Cancels (H : Matrix I I ℂ) (X : Matrix I I ℝ) : Prop :=
  ∀ i t : I, i ≠ t → ∀ a : ℝ,
    (∑ j ∈ Finset.univ.filter (fun j => X i j - X t j = a),
      H i j * conj (H t j)) = 0

/-- Every equality of row differences for `X` persists for `Y`. -/
@[expose] def Respects (X : Matrix I I ℝ) (Y : Matrix I I ℚ) : Prop :=
  ∀ i t j l : I, X i j - X t j = X i l - X t l →
    Y i j - Y t j = Y i l - Y t l

theorem grouped (d : I → ℝ) (w v : I → ℂ)
    (zero : ∀ a : ℝ, (∑ j ∈ Finset.univ.filter (fun j => d j = a), w j) = 0)
    (same : ∀ j l, d j = d l → v j = v l) : (∑ j, w j * v j) = 0 := by
  let A := Finset.univ.image d
  calc
    _ = ∑ j, ∑ a ∈ A, if d j = a then w j * v j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      have hj : d j ∈ A := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      simp [hj]
    _ = ∑ a ∈ A, ∑ j ∈ Finset.univ.filter (fun j => d j = a), w j * v j := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      obtain ⟨l,_,hl⟩ := Finset.mem_image.mp ha
      calc
        _ = ∑ j ∈ Finset.univ.filter (fun j => d j = a), w j * v l := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [same j l ((Finset.mem_filter.mp hj).2.trans hl.symm)]
        _ = 0 := by rw [← Finset.sum_mul, zero a, zero_mul]

/-- Rational solution space of the linearized row equations. -/
abbrev rationalRows (H : Matrix I I ℂ) := Exceptional.space (Rat.castHom ℂ) H

theorem rational_member {H : Matrix I I ℂ} {X : Matrix I I ℝ} {Y : Matrix I I ℚ}
    (h : Cancels H X) (he : Respects X Y) : Y ∈ rationalRows H := by
  change BHT11Prime.MarkCut.Ordered (Rat.castHom ℂ) H Y
  intro i t ne
  refine grouped (fun j => X i j - X t j) (fun j => H i j * conj (H t j))
    (fun j => Rat.castHom ℂ (Y i j) - Rat.castHom ℂ (Y t j)) (h i t ne) ?_
  intro j l e
  rw [← map_sub, ← map_sub, he i t j l e]

end BHMain.Pattern
