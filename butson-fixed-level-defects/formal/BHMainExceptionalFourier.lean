module

public import BHT11LevelsStatement
public import BHMainExceptionalSpaces
public import Mathlib.RingTheory.RootsOfUnity.Complex

import BHMainExceptionalPhase
import BHMainExceptionalGrid

public section

noncomputable section

namespace BHMain.Exceptional
open BHT11Amplify renaming product → grid
open BHT11Amplify BHT11Levels
open scoped ComplexConjugate

/-- Tensor square of the order-`k` Fourier matrix with phase base `z`. -/
def twofold (k : ℕ) (z : ℂ) := grid (fourier k z) (fourier k z)

variable {k : ℕ} {z : ℂ}

theorem twofold_power (hz : IsPrimitiveRoot z k) (i j : ZMod k × ZMod k) :
    twofold k z i j ^ k = 1 := by
  change (phase z (i.1*j.1) * phase z (i.2*j.2)) ^ k = 1
  rw [mul_pow, phase_power hz, phase_power hz, one_mul]

theorem twofold_hadamard [NeZero k] (hz : IsPrimitiveRoot z k) : hadamard (twofold k z) :=
  grid_hadamard (fourier_hadamard hz) (fourier_hadamard hz)

theorem level_dvd (hk : 1 < k) (hz : IsPrimitiveRoot z k)
    {m : ℕ} (hm : m ∈ attainable (twofold k z)) : k ∣ m := by
  obtain ⟨_,a,b,_,_,powers⟩ := hm
  let o : ZMod k × ZMod k := (0,0)
  let p : ZMod k × ZMod k := (1,0)
  have one : (1 : ZMod k).val = 1 := by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (n:=k) (a:=1) hk
  have d : (a p * z * b p)^m = 1 := by
    simpa [p, twofold, grid, fourier, phase, one] using powers p p
  have u : (a o * b p)^m = 1 := by
    simpa [o, p, twofold, grid, fourier, phase] using powers o p
  have v : (a p * b o)^m = 1 := by
    simpa [p, o, twofold, grid, fourier, phase] using powers p o
  have w : (a o * b o)^m = 1 := by
    simpa [o, twofold, grid, fourier, phase] using powers o o
  apply hz.dvd_of_pow_eq_one
  have e : (a p * z * b p)^m * (a o * b o)^m =
      (a o * b p)^m * (a p * b o)^m * z^m := by
    simp only [← mul_pow]
    congr 1
    ring
  rw [d, u, v, w] at e
  simpa using e.symm

theorem twofold_least (hk : 1 < k) (hz : IsPrimitiveRoot z k) :
    IsLeast (attainable (twofold k z)) k := by
  refine ⟨⟨by omega, fun _ => 1, fun _ => 1, ?_, ?_, ?_⟩, ?_⟩
  · intro i; simp
  · intro j; simp
  · intro i j; simpa using twofold_power hz i j
  · intro m hm
    exact Nat.le_of_dvd hm.1 (level_dvd hk hz hm)

variable [NeZero k]

theorem twofold_positive {K : Type} [Field K] (σ : K →+* ℂ)
    (hk : 1 < k) (hz : IsPrimitiveRoot z k) (a b : ZMod k × ZMod k) :
    0 < held σ (twofold k z) a b := by
  have one : (1 : ZMod k).val = 1 := by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (n:=k) (a:=1) hk
  have hne : (1 : ZMod k) ≠ 0 := by
    intro e
    have h := (ZMod.val_eq_zero (1 : ZMod k)).mpr e
    omega
  let : Nontrivial (ZMod k) := ⟨⟨1,0,hne⟩⟩
  exact grid_positive σ (fourier k z) (A:=fourier k z) (fourier_hadamard hz).2.2 a b

theorem domains (hk : 1 < k) :
    ∃ H : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ,
      hadamard H ∧ (∀ i j, H i j ^ k = 1) ∧ IsLeast (attainable H) k ∧
      0 < full Complex.ofRealHom H ∧
      ∀ a b, 0 < held Complex.ofRealHom H a b ∧ 0 < held (Rat.castHom ℂ) H a b := by
  have hz := Complex.isPrimitiveRoot_exp k (NeZero.ne k)
  refine ⟨twofold k _, twofold_hadamard hz, twofold_power hz, twofold_least hk hz,
    full_pos _ _, ?_⟩
  intro a b
  exact ⟨twofold_positive _ hk hz a b, twofold_positive _ hk hz a b⟩

theorem first_domain :
    ∃ H : Matrix Unit Unit ℂ,
      hadamard H ∧ IsLeast (attainable H) 1 ∧ 0 < full Complex.ofRealHom H := by
  let H : Matrix Unit Unit ℂ := Matrix.of fun _ _ => 1
  refine ⟨H, ?_, ?_, full_pos _ _⟩
  · refine ⟨by simp [H], by simp [H], ?_⟩
    intro i j ne
    exact False.elim (ne (Subsingleton.elim _ _))
  · refine ⟨⟨by decide, fun _ => 1, fun _ => 1, by simp, by simp, by simp [H]⟩, ?_⟩
    intro n hn
    exact hn.1

end BHMain.Exceptional
