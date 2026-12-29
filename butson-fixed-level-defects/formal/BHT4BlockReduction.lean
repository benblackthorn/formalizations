module

public import BHP3GaussAddresses
public import BHP3MinorLift
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Fin


public section

/- Fourier basis (e0-e1,e2,e3), not a physical diagonal.
   Reduce the integral polynomial first. Both powers use 10 copies,
   with one additional copy each of the second and inverse blocks. -/
namespace BHT4Block

open BHP3Rect.Gauss BHP3Minor

open BHP3Minor.Lift renaming Raw → Mat

section Universal

variable {K S : Type*} [CommRing K] [CommRing S]

/-- Integral commutator expression with the return factor supplied separately. -/
@[expose] def raw (A B R : Mat K) : Mat K :=
  A^10 * (B * A^10 * R) - (B * A^10 * R) * A^10

/-- First diagonal entry of the unscaled commutator in the three-dimensional Fourier block. -/
def entry (z : K) : K :=
  raw (genericBlock z) (genericBlock (z^3)) (genericBlock (z^2)) 0 0

theorem map_raw (ρ : K →+* S) (A B R : Mat K) :
    (raw A B R).map ρ = raw (A.map ρ) (B.map ρ) (R.map ρ) := by
  unfold raw
  rw [Matrix.map_sub ρ (map_sub ρ)]
  simp only [Matrix.map_mul, Matrix.map_pow]

theorem map_entry (ρ : K →+* S) (z : K) : ρ (entry z) = entry (ρ z) := by
  have e := map_raw ρ (genericBlock z) (genericBlock (z^3)) (genericBlock (z^2))
  have h := congrArg (fun T : Mat S => T 0 0) e
  simpa only [entry, Matrix.map_apply, map_generic, map_pow] using h

private theorem scale_pow (d : K) (A : Mat K) (n : ℕ) :
    (d • A)^n = d^n • A^n := by
  induction n with
  | zero => simp only [pow_zero, one_smul]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, pow_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem scale_entry (d z : K) :
    raw (d • genericBlock z) (d • genericBlock (z^3))
      (d • genericBlock (z^2)) 0 0 = d^22 * entry z := by
  simp only [entry, raw, scale_pow, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end Universal

/-- Generic block for the square of the specialized fifth root modulo eleven. -/
def R11 : Mat F := !![0,3,2; 6,9,5; 4,5,4]
/-- Square of the first reduced block modulo eleven. -/
private def A2 : Mat F := !![2,3,4; 6,9,7; 8,7,5]
/-- Fourth power of the first reduced block modulo eleven. -/
private def A4 : Mat F := !![10,6,5; 1,5,1; 10,1,7]
/-- Eighth power of the first reduced block modulo eleven. -/
private def A8 : Mat F := !![2,7,3; 3,10,6; 6,6,1]
/-- Tenth power of the first specialized block modulo eleven. -/
def D : Mat F := !![4,2,6; 4,9,2; 1,2,5]
/-- Product of the second reduced block with the tenth power of the first. -/
private def YD : Mat F := !![0,4,5; 6,2,4; 10,1,6]
/-- Product of the second block, the tenth power and the return block modulo eleven. -/
def G : Mat F := !![0,6,7; 6,1,5; 8,3,5]

theorem inputs :
    genericBlock (3 : F) = X ∧ genericBlock ((3 : F)^3) = Y ∧
    genericBlock ((3 : F)^2) = R11 := by
  refine ⟨?_,?_,?_⟩ <;> apply Matrix.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> decide

theorem tenth : X^10 = D := by
  have p2 : X^2 = A2 := by
    rw [pow_two]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_three] <;> decide
  have p4 : X^4 = A4 := by
    rw [show (4 : ℕ) = 2+2 by decide, pow_add, p2]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_three] <;> decide
  have p8 : X^8 = A8 := by
    rw [show (8 : ℕ) = 4+4 by decide, pow_add, p4]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_three] <;> decide
  rw [show (10 : ℕ) = 8+2 by decide, pow_add, p8, p2]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_three] <;> decide

theorem conjugate_four : Y * D * R11 = G := by
  have left : Y * D = YD := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_three] <;> decide
  rw [left]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_three] <;> decide

theorem raw_seven : entry (3 : F) = 7 := by
  obtain ⟨a,b,c⟩ := inputs
  unfold entry raw
  rw [a,b,c,tenth,conjugate_four,Matrix.sub_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  decide

end BHT4Block
