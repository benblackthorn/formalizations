module

public import BHT10PrimeCyclotomic
public import Mathlib.Data.Fintype.Card

public section

/- Group rational coefficients at all exponents, including missing ones. -/
noncomputable section

namespace BHT10.Rational

open Fourier

variable {p : ℕ} [Fact p.Prime]

/-- Sum coefficients over the fibre of a specified exponent. -/
def lump (e : ZMod p → ZMod p) (d : ZMod p → ℚ) (x : ZMod p) : ℚ :=
  ∑ j, if e j = x then d j else 0

theorem mass (e : ZMod p → ZMod p) (d : ZMod p → ℚ) :
    (∑ x, lump e d x) = ∑ j, d j := by
  unfold lump
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (e j)]
  · rw [ite_eq_left rfl]
  · intro x _ h
    exact ite_eq_right (Ne.symm h)
  · simp

theorem weighted (e : ZMod p → ZMod p) (d : ZMod p → ℚ) :
    sumMark (lump e d) = ∑ j, mark (e j) * algebraMap ℚ ℂ (d j) := by
  simp only [sumMark, lump, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (e j)]
  · rw [ite_eq_left rfl]
  · intro x _ h
    rw [ite_eq_right (Ne.symm h), map_zero, mul_zero]
  · simp

theorem at_single (e : ZMod p → ZMod p) (d : ZMod p → ℚ) (j : ZMod p)
    (h : ∀ u, e u = e j → u = j) : lump e d (e j) = d j := by
  unfold lump
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl]
  · intro u _ ne
    exact ite_eq_right (fun z => ne (h u z))
  · simp

theorem at_perm (e : ZMod p → ZMod p) (d : ZMod p → ℚ)
    (h : sumMark (lump e d) = 0) (hi : Function.Injective e)
    (j k : ZMod p) : d j = d k := by
  have s (i : ZMod p) := at_single e d i (fun _ z => hi z)
  exact (s j).symm.trans ((flat _ h (e j) (e k)).trans (s k))

theorem at_hole (e : ZMod p → ZMod p) (d : ZMod p → ℚ)
    (h : sumMark (lump e d) = 0) (hn : ¬ Function.Injective e)
    (x : ZMod p) : lump e d x = 0 := by
  classical
  have miss : ∃ z, ∀ j, e j ≠ z := by
    by_contra no
    apply hn
    apply Finite.injective_iff_surjective.mpr
    intro z
    by_contra none
    exact no ⟨z, fun j hj => none ⟨j,hj⟩⟩
  obtain ⟨z,hz⟩ := miss
  rw [flat _ h x z]
  exact Finset.sum_eq_zero fun j _ => ite_eq_right (hz j)

end BHT10.Rational
