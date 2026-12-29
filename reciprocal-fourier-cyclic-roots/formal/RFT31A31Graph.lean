module

public import RFT31A31Bound
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Algebra.Polynomial.AlgebraMap

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open Polynomial

/-- Both columns come from ONE polynomial over the rationals. -/
@[expose] def Path31 (z w a b : ℂ) : Prop :=
  ∃ P : ℚ[X], aeval z P = a ∧ aeval w P = b

namespace Path31
variable {z w a b c d : ℂ}

theorem zero {N : ℕ} (h : Path31 z w a b)
    (hn : 0 < N) (hz : IsPrimitiveRoot z N) (hw : IsPrimitiveRoot w N)
    (ha : a = 0) : b = 0 := by
  obtain ⟨P,hP,hQ⟩ := h
  have hd : minpoly ℚ z ∣ P := by
    rw [minpoly.dvd_iff]
    exact hP.trans ha
  rw [← cyclotomic_eq_minpoly_rat hz hn, cyclotomic_eq_minpoly_rat hw hn,
    minpoly.dvd_iff] at hd
  exact hQ.symm.trans hd

theorem rat (r : ℚ) : Path31 z w (algebraMap ℚ ℂ r) (algebraMap ℚ ℂ r) :=
  ⟨C r, by rw [aeval_C], by rw [aeval_C]⟩

theorem int (A : ℤ) : Path31 z w (A : ℂ) (A : ℂ) :=
  ⟨(A : ℚ[X]), by rw [map_intCast], by rw [map_intCast]⟩

theorem add (h : Path31 z w a b) (k : Path31 z w c d) :
    Path31 z w (a+c) (b+d) := by
  obtain ⟨P,hP,hQ⟩ := h
  obtain ⟨R,hR,hS⟩ := k
  exact ⟨P+R, by rw [map_add,hP,hR], by rw [map_add,hQ,hS]⟩

theorem sub (h : Path31 z w a b) (k : Path31 z w c d) :
    Path31 z w (a-c) (b-d) := by
  obtain ⟨P,hP,hQ⟩ := h
  obtain ⟨R,hR,hS⟩ := k
  exact ⟨P-R, by rw [map_sub,hP,hR], by rw [map_sub,hQ,hS]⟩

theorem mul (h : Path31 z w a b) (k : Path31 z w c d) :
    Path31 z w (a*c) (b*d) := by
  obtain ⟨P,hP,hQ⟩ := h
  obtain ⟨R,hR,hS⟩ := k
  exact ⟨P*R, by rw [map_mul,hP,hR], by rw [map_mul,hQ,hS]⟩

theorem neg (h : Path31 z w a b) : Path31 z w (-a) (-b) := by
  obtain ⟨P,hP,hQ⟩ := h
  exact ⟨-P, by rw [map_neg,hP], by rw [map_neg,hQ]⟩

theorem pow (h : Path31 z w a b) (i : ℕ) : Path31 z w (a^i) (b^i) := by
  obtain ⟨P,hP,hQ⟩ := h
  exact ⟨P^i, by rw [map_pow,hP], by rw [map_pow,hQ]⟩

end Path31
end RFT31.OriginalSix.Pilot
