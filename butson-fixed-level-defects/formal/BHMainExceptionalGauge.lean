module

import Mathlib.LinearAlgebra.Dimension.Finite
public import BHMainExceptionalSpaces
public import BHT11LevelsStatement
import BHT11DirectExceptional

public section

noncomputable section

namespace BHMain.Exceptional
open BHT11Amplify BHT11Levels BHT11Prime.MarkCut
open scoped ComplexConjugate BigOperators

variable {I K : Type} [Fintype I] [Field K]

theorem gauge_hadamard {H : Matrix I I ℂ} (hh : hadamard H) {r c : I → ℂ}
    (hr : ∀ i, r i * conj (r i) = 1) (hc : ∀ j, c j * conj (c j) = 1) :
    hadamard (gauge H r c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [phase_row H hc, hr, hh.1, mul_one]
  · intro i
    simp_rw [phase_row H hc]
    rw [← Finset.mul_sum, hr, one_mul, hh.2.1]
  · intro i t ne
    simp_rw [phase_row H hc]
    rw [← Finset.mul_sum, hh.2.2 _ _ ne, mul_zero]

theorem equal_at_attainable [Nonempty I] {k : ℕ} (small : exceptional k)
    {H : Matrix I I ℂ} (hh : hadamard H) (att : k ∈ attainable H) :
    full Complex.ofRealHom H = rational H ∧
    ∀ a b : I, held Complex.ofRealHom H a b = held (Rat.castHom ℂ) H a b := by
  obtain ⟨_,r,c,hr,hc,hk⟩ := att
  have e := BHT11Direct.Small.alphabet small I (gauge H r c) hk (gauge_hadamard hh hr hc)
  unfold rational at e
  rw [full_space Complex.ofRealHom, full_space (Rat.castHom ℂ),
    gauge_space Complex.ofRealHom H hr hc, gauge_space (Rat.castHom ℂ) H hr hc,
    ← full_space Complex.ofRealHom, ← full_space (Rat.castHom ℂ)] at e
  refine ⟨e, ?_⟩
  intro a b
  rw [cut_full Complex.ofRealHom H hh a b, cut_full (Rat.castHom ℂ) H hh a b] at e
  exact Nat.add_left_cancel e

theorem empty_one {H : Matrix I I ℂ} (hh : hadamard H) (att : 1 ∈ attainable H)
    (σ : K →+* ℂ) (a b : I) : held σ H a b = 0 := by
  obtain ⟨_,r,c,hr,hc,hk⟩ := att
  have ones (i j : I) : gauge H r c i j = 1 := by
    simpa only [pow_one, gauge, Matrix.of_apply] using hk i j
  have same (i : I) : i = a := by
    by_contra ne
    have off := (gauge_hadamard hh hr hc).2.2 i a ne
    let : Nonempty I := ⟨a⟩
    have nz : (Fintype.card I : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := I)).ne'
    exact nz (by simp [ones] at off)
  have e : marked (space σ H) a b = ⊥ := by
    apply eq_bot_iff.mpr
    intro X hX
    have vanish := ((mem_marked _ a b X).mp hX).2.1
    rw [Submodule.mem_bot]
    apply Matrix.ext
    intro i j
    rw [same i, vanish, Matrix.zero_apply]
  unfold held
  rw [e]
  simp

end BHMain.Exceptional
