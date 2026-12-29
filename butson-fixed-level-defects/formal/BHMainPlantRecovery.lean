module

public import BHMainPlantIntertwiner

public section

noncomputable section
namespace BHMain.Plant.Fourier
open scoped ComplexConjugate

variable {m : ℕ} {D : Type} [Fintype D] [DecidableEq D] [NeZero m] {ζ : ℂ}

omit [DecidableEq D] [NeZero m] in
theorem char_symm (ζ : ℂ) (a x : Axis m D) : char ζ a x = char ζ x a := by
  unfold char value
  rw [mul_comm a.1 x.1, dot_swap a.2 x.2]

/-- Recover a row of an arbitrary operator on a physical cell, not an assumed
    inverse transform on the site space. -/
theorem recover (hz : IsPrimitiveRoot ζ m) (K : Cell m D → ℂ)
    (C : Block m D) (x : Axis m D) :
    (∑ a : Axis m D, conj (char ζ a x) *
      (∑ l : Cell m D, K l * beam ζ (assemble C a) l)) = K (place C x) := by
  let n := (Fintype.card (Axis m D) : ℂ)
  have hn : n≠0 := volume_ne m D
  calc
    _ = ∑ y : Axis m D, ∑ a : Axis m D, (n⁻¹*K (place C y)) *
        (conj (char ζ x a) * char ζ y a) := by
      simp only [collapse, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro y _
      refine Finset.sum_congr rfl ?_
      intro a _
      change conj (char ζ a x) * (K (place C y) * (n⁻¹ * char ζ a y)) = _
      rw [char_symm ζ a x, char_symm ζ a y]
      ring
    _ = ∑ y : Axis m D, (n⁻¹*K (place C y)) * (if x=y then n else 0) := by
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [← Finset.mul_sum, orthogonal hz]
    _ = _ := by
      rw [Finset.sum_eq_single x]
      · rw [ite_eq_left (show x=x from rfl), mul_right_comm, inv_mul_cancel₀ hn, one_mul]
      · intro y _ ne
        rw [ite_eq_right (Ne.symm ne), mul_zero]
      · simp

theorem beam_ext (hz : IsPrimitiveRoot ζ m) {A B : Matrix (Cell m D) (Cell m D) ℂ}
    (h : ∀ p : Site m D, A.mulVec (beam ζ p) = B.mulVec (beam ζ p)) : A=B := by
  apply Matrix.ext
  rintro i ⟨⟨z,s⟩,k,x⟩
  let C : Block m D := (s,k)
  let y : Axis m D := (z,x)
  change A i (place C y) = B i (place C y)
  rw [← recover hz (A i) C y, ← recover hz (B i) C y]
  refine Finset.sum_congr rfl ?_
  intro a _
  exact congrArg (fun z' : ℂ => conj (char ζ a y) * z') (congrFun (h (assemble C a)) i)

end BHMain.Plant.Fourier
end
