module

public import ConductorDescent.Applications.UnitTest
public import ConductorDescent.Applications.MotionAngles
public import ConductorDescent.Applications.RefinementDense
import ConductorDescent.Applications.PlaneRead

/-!
# Reading the chosen heights modulo four

At every physical site the angular speed determines its
height. The reading records all its possible residues.
-/

public section

namespace ConductorDescent.UnitLift

open Motion Pooled

open Refinement

variable {u v : Word} {x : List ℕ} {t d r : ℕ}
    {A : CyclicTime 29 → ℂ} {ζ : ℂ} {h : ℂ → ℝ} {U : Heights}

private theorem height_at (hζ : IsPrimitiveRoot ζ 25) (hd : 0 < d) (hl : d < 25)
    (he : ∀ z ∈ labels A, ∃ i < 25, ζ ^ i = z ∧
      h z = (Dilation.center 25 (i * d) : ℝ) * ζ.arg)
    (hu : Rates A U (12 / factor d) h ((factor d : ℝ) * ζ.arg)) (j : CyclicTime 29) :
    ∃ i ∈ Dilation.digits 25 ζ (labels A), height d i = U j := by
  have hm := label_mem A j
  obtain ⟨i, hi, hp, ha⟩ := he _ hm
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hp.symm ▸ hm⟩, ?_⟩
  have hf := (digit_shape hd hl hi).2.1
  rw [hu.speed, ← hf, Int.cast_mul, Int.cast_natCast, mul_comm (factor d : ℝ) (height d i : ℝ),
    mul_assoc] at ha
  exact_mod_cast (mul_right_cancel₀ (nonzero_rate hζ hd hl) ha).symm

theorem broad_of_full (hr : Reading u v x t) (hr' : r < 2) (hζ : IsPrimitiveRoot ζ 25)
    (hd : 0 < d) (hl : d < 25) (hx : Dilation.digits 25 ζ (labels A) = digits (row u v r))
    (he : ∀ z ∈ labels A, ∃ i < 25, ζ ^ i = z ∧
      h z = (Dilation.center 25 (i * d) : ℝ) * ζ.arg)
    (hu : Rates A U (12 / factor d) h ((factor d : ℝ) * ζ.arg)) (hf : Full U) :
    (broad x d r).testBit t = true := by
  have hit (k : Fin 4) : (attained x d r k.val).testBit t = true := by
    obtain ⟨j, hj⟩ := hf k
    obtain ⟨i, hi, hg⟩ := height_at hζ hd hl he hu j
    rw [hx] at hi
    have hp := hr.covers hi
    refine Plane.union_iff.mpr ⟨i, hp, ?_⟩
    rw [hg, ite_eq_left hj]
    exact (hr.present_bit hr' hp).mpr hi
  rw [broad, Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨hit 1, hit 2⟩, hit 3⟩

end ConductorDescent.UnitLift
