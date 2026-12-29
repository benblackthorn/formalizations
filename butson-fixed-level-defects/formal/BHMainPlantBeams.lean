module

public import BHMainPlantOrthogonal

public section

noncomputable section
namespace BHMain.Plant.Fourier
open scoped ComplexConjugate

variable {m : ℕ} {D : Type}

/-- The vector and residue held fixed in the partial Fourier transform. -/
@[expose] def block (p : Site m D) : Block m D := (p.1,p.2.1)
/-- Character frequency on the coordinates transformed within one block. -/
@[expose] def pitch (p : Site m D) : Axis m D := p.2.2
/-- Combine a block index and a Fourier frequency into one transformed coordinate. -/
@[expose] def assemble (A : Block m D) (a : Axis m D) : Site m D := (A.1,A.2,a)

/-- The two factors of a physical cell are its row and column, in that order. -/
@[expose] def place (A : Block m D) (x : Axis m D) : Cell m D := ((x.1,A.1),(A.2,x.2))

/-- Reorder the physical coordinates by block and within-block position. -/
def pack (m : ℕ) (D : Type) : Block m D × Axis m D ≃ Cell m D where
  toFun v := place v.1 v.2
  invFun i := ((i.1.2,i.2.1),(i.1.1,i.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem site_eq {p q : Site m D} (e : block p=block q) (f : pitch p=pitch q) :
    p=q := by
  change assemble (block p) (pitch p) = assemble (block q) (pitch q)
  rw [e,f]

variable [Fintype D] [DecidableEq D] [NeZero m] {ζ : ℂ}

/-- Column of the inverse partial Fourier transform; n is the order of H. -/
def beam (ζ : ℂ) (p : Site m D) (i : Cell m D) : ℂ :=
  if (i.1.2,i.2.1) = block p then
    (Fintype.card (Axis m D) : ℂ)⁻¹ * char ζ (pitch p) (i.1.1,i.2.2)
  else 0

/-- Unnormalized Fourier coefficient of the array in the selected block. -/
@[expose] def read (ζ : ℂ) (p : Site m D) (X : Cell m D → ℂ) : ℂ :=
  ∑ x : Axis m D, conj (char ζ (pitch p) x) * X (place (block p) x)

theorem beam_place (ζ : ℂ) (p : Site m D) (A : Block m D) (x : Axis m D) :
    beam ζ p (place A x) =
      if A = block p then
        (Fintype.card (Axis m D) : ℂ)⁻¹ * char ζ (pitch p) x else 0 := by rfl

theorem read_beam (hz : IsPrimitiveRoot ζ m) (p q : Site m D) :
    read ζ p (beam ζ q) = if p=q then 1 else 0 := by
  unfold read
  by_cases e : block p=block q
  · simp only [beam_place, ite_eq_left e]
    calc
      _ = (Fintype.card (Axis m D) : ℂ)⁻¹ *
          (∑ x : Axis m D, conj (char ζ (pitch p) x) * char ζ (pitch q) x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro x _
        ring
      _ = _ := by
        rw [orthogonal hz]
        by_cases d : pitch p=pitch q
        · rw [ite_eq_left d, ite_eq_left (site_eq e d), inv_mul_cancel₀ (volume_ne m D)]
        · have ne : p≠q := fun h => d (congrArg pitch h)
          rw [ite_eq_right d, ite_eq_right ne, mul_zero]
  · have ne : p≠q := fun h => e (congrArg block h)
    simp [beam_place, e, ne]

theorem beam_injective (hz : IsPrimitiveRoot ζ m) :
    Function.Injective (beam (m:=m) (D:=D) ζ) := by
  intro p q e
  by_contra ne
  have bad := congrArg (read ζ p) e
  simp [read_beam hz, ne] at bad

theorem collapse (ζ : ℂ) (p : Site m D) (K : Cell m D → ℂ) :
    (∑ y : Cell m D, K y * beam ζ p y) =
      ∑ x : Axis m D, K (place (block p) x) *
        ((Fintype.card (Axis m D) : ℂ)⁻¹ * char ζ (pitch p) x) := by
  calc
    _ = ∑ v : Block m D × Axis m D,
        K (place v.1 v.2) * beam ζ p (place v.1 v.2) := by
      symm
      exact Fintype.sum_equiv (pack m D) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (block p)]
      · simp [beam_place]
      · intro A _ ne
        simp [beam_place, ne]
      · simp

end BHMain.Plant.Fourier
end
