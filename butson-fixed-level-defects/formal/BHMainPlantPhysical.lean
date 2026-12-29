module

public import BHMainPlantProduct
public import BHMainPlantRows

public section

noncomputable section

namespace BHMain.Plant.Test
open BHT11Amplify (hadamard)
open BHT11Levels (attainable)
open BHMain.Plant.Fourier
open Butson.TensorScale.Literal (pair)
open Butson.SheetMeasure
open Butson.SheetMeasure.Physical (Balanced)
open scoped BigOperators ComplexConjugate

variable {m : ℕ} [NeZero m] {D : Type} [Fintype D] [DecidableEq D] {ζ : ℂ}

omit [NeZero m] [DecidableEq D] in
theorem raw (hz : IsPrimitiveRoot ζ m) (P : Family m D) (i j : Axis m D) :
    H P ζ i j ^ m = 1 := by
  change (ζ ^ (digit P i j).val)^m = 1
  rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]

omit [DecidableEq D] in
theorem corner (hz : IsPrimitiveRoot ζ m) (P : Family m D) : BHMain.Box.exhibits (H P ζ) ζ := by
  have one : phase ζ (1 : ZMod m) = ζ := by
    by_cases e : m = 1
    · subst m
      have eq : ζ = 1 := by simpa using hz.pow_eq_one
      simp [phase, eq]
    · have pos := NeZero.ne m
      have n : (1 : ZMod m).val = 1 := by
        simpa only [Nat.cast_one] using
          (ZMod.val_natCast_of_lt (n:=m) (a:=1) (by omega))
      simp only [phase, n, pow_one]
  have zero : phase ζ (0 : ZMod m) = 1 := by simp [phase]
  have empty (v : Vec m D) : dot v 0 = 0 := by simp [dot]
  refine ⟨(1,0),(0,0),(1,0),(0,0),?_⟩
  simp only [H, Matrix.of_apply, digit, empty, mul_zero, one_mul,
    add_zero, one, zero, mul_one]

theorem valid (hz : IsPrimitiveRoot ζ m) (P : Family m D) : hadamard (H P ζ) := by
  have flat (i j : Axis m D) : H P ζ i j * conj (H P ζ i j) = 1 :=
    phase_unit hz (digit P i j)
  refine ⟨flat, ?_, off hz P⟩
  intro i
  simp_rw [flat]
  simp

theorem original (hz : IsPrimitiveRoot ζ m) (P : Family m D) :
    Balanced (H P ζ) ∧ (∀ i j, H P ζ i j ^ m = 1) ∧
    IsLeast (attainable (H P ζ)) m := by
  have pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  exact ⟨BHMain.Box.balanced (valid hz P), raw hz P,
    BHMain.Box.least pos hz (raw hz P) (corner hz P)⟩

theorem tower (hz : IsPrimitiveRoot ζ m) (P : Family m D) {r : ℕ} (hr : 0 < r) :
    Balanced (Moments.tensor r (pair (H P ζ))) ∧
    (∀ i j, Moments.tensor r (pair (H P ζ)) i j ^ m = 1) ∧
    IsLeast (attainable (Moments.tensor r (pair (H P ζ)))) m :=
  BHMain.Box.paired_exact (Nat.pos_of_ne_zero (NeZero.ne m)) hr hz
    (valid hz P) (raw hz P) (corner hz P)

end BHMain.Plant.Test
