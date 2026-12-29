module

public import BHMainPlantOrthogonal

public section

noncomputable section

namespace BHMain.Plant.Test
open BHMain.Plant.Fourier
open scoped BigOperators ComplexConjugate

variable {m : ℕ} [NeZero m] {D : Type} [Fintype D] [DecidableEq D] {ζ : ℂ}

theorem cancel_vector (hz : IsPrimitiveRoot ζ m) {u v : Vec m D} (hne : u ≠ v) :
    (∑ x : Vec m D, phase ζ (dot u x - dot v x)) = 0 := by
  have n : (u-v : Vec m D) ≠ zeroV := by
    change u - v ≠ 0
    exact sub_ne_zero.mpr hne
  calc
    _ = ∑ x : Vec m D, phase ζ (dot (u-v) x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    _ = 0 := vector_vanish hz n

omit [DecidableEq D] in
theorem row_ratio (hz : IsPrimitiveRoot ζ m) (P : Family m D) (i l : Axis m D)
    (j : ZMod m) (x : Vec m D) :
    H P ζ i (j,x) * conj (H P ζ l (j,x)) =
      phase ζ ((i.1-l.1)*j) * phase ζ (dot (P j i.2) x - dot (P j l.2) x) := by
  change phase ζ (i.1*j + dot (P j i.2) x) *
      conj (phase ζ (l.1*j + dot (P j l.2) x)) = _
  rw [← phase_sub hz, ← phase_add hz]
  congr 1
  ring

theorem off (hz : IsPrimitiveRoot ζ m) (P : Family m D)
    (i l : Axis m D) (ne : i ≠ l) :
    (∑ j, H P ζ i j * conj (H P ζ l j)) = 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [row_ratio hz]
  by_cases e : i.2 = l.2
  · have n : i.1 ≠ l.1 := fun h => ne (Prod.ext h e)
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro x _
    simp_rw [e, sub_self]
    rw [← Finset.sum_mul, scalar_vanish hz (sub_ne_zero.mpr n), zero_mul]
  · apply Finset.sum_eq_zero
    intro j _
    have n : P j i.2 ≠ P j l.2 := fun h => e ((P j).injective h)
    rw [← Finset.mul_sum, cancel_vector hz n, mul_zero]

end BHMain.Plant.Test
