module

public import ConductorDescent.SmallNorm.TernaryDigest
import ConductorDescent.SmallNorm.Generators

/-!
# Three comparisons independent of the generators

The first comparison uses the constant character. The second uses
the quadratic character, squaring its invariant to remove a sign.
The last comparison sums the four individual invariants. Replacing
the fifth root by its square cycles these four terms. Simultaneous
conjugation acts by a rotation through five positions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Fin.CommRing

universe u

variable {G : Type u} [Group G] [Fintype G] {e f : Fin 11 ≃ G} {z w y v : ℂ}

/-- The three residues compared independently of the clock and generators. -/
structure Stamp where
  /-- Cubic invariant of the constant character profile. -/
  initial : Residue
  /-- Square of the cubic invariant of the quadratic character profile. -/
  middle : Residue
  /-- Sum of the cubic invariants in the four individual fifth-root directions. -/
  last : Residue

/-- The outer residues cancel in pairs and the two middle residues coincide. -/
@[expose]
def Opposite (x y : Stamp) : Prop :=
  x.initial + y.initial = 0 ∧ x.middle = y.middle ∧ x.last + y.last = 0

/-- Form the three comparisons from the six profiles. -/
@[expose]
noncomputable def record (P Q a b c d : Profile) : Stamp :=
  ⟨invariant P, invariant Q ^ 2, invariant a + invariant b + invariant c + invariant d⟩

/-- Constant character profile in the order of the ten lags. -/
@[expose]
noncomputable def pulse (A : G → ℂ) (e : Fin 11 ≃ G) (z w : ℂ) (i : Fin 10) :=
  main A (e (lag i)) z w

/-- Quadratic character profile in the order of the ten lags. -/
@[expose]
noncomputable def signedPulse (A : G → ℂ) (e : Fin 11 ≃ G) (z w : ℂ) (i : Fin 10) :=
  quadratic A (e (lag i)) z w

/-- Lag profile for the specified fifth-root direction. -/
@[expose]
noncomputable def single (A : G → ℂ) (e : Fin 11 ≃ G) (z w : ℂ) (i : Fin 10) :=
  delta A (e (lag i)) z w

/-- Combine the six lag profiles of a row into three comparison residues. -/
@[expose]
noncomputable def stamp (A : G → ℂ) (e : Fin 11 ≃ G) (z w : ℂ) :=
  record (pulse A e z w) (signedPulse A e z w)
    (single A e z w) (single A e (z ^ 2) w) (single A e (z ^ 3) w) (single A e (z ^ 4) w)

theorem stamp_clock (A : G → ℂ) (z w : ℂ) (a : Clock e) (b : Clock f) :
    stamp A e z w = stamp A f z w := by
  obtain ⟨j, eq⟩ := a.same b
  have p : invariant (pulse A e z w) = invariant (pulse A f z w) :=
    invariant_shift (j := j) fun i => by rw [pulse, pulse, eq]
  have q : invariant (signedPulse A e z w) = invariant (signedPulse A f z w) :=
    invariant_shift (j := j) fun i => by rw [signedPulse, signedPulse, eq]
  have r (x : ℂ) : invariant (single A e x w) = invariant (single A f x w) :=
    invariant_shift (j := j) fun i => by rw [single, single, eq]
  simp only [stamp, record, p, q, r]

theorem stamp_star (A : G → ℂ) (z w : ℂ) (a : Clock e) :
    stamp A e z w = stamp A e (star z) (star w) := by
  have p : invariant (pulse A e z w) = invariant (pulse A e (star z) (star w)) :=
    invariant_shift (j := 5) fun i => by rw [pulse, pulse, a.negative, main_star]
  have q : invariant (signedPulse A e z w) = invariant (signedPulse A e (star z) (star w)) :=
    invariant_shift (j := 5) fun i => by rw [signedPulse, signedPulse, a.negative, quadratic_star]
  have r (x : ℂ) : invariant (single A e x w) = invariant (single A e (star x) (star w)) :=
    invariant_shift (j := 5) fun i => by rw [single, single, a.negative, delta_star]
  rw [stamp, stamp, record, record, p, q, r z, r (z ^ 2), r (z ^ 3), r (z ^ 4)]
  simp only [star_pow]

theorem stamp_square (A : G → ℂ) (e : Fin 11 ≃ G) (w : ℂ) (hz : z ^ 5 = 1) :
    stamp A e (z ^ 2) w = stamp A e z w := by
  have a : (z ^ 2) ^ 2 = z ^ 4 := by rw [← pow_mul]
  have b : (z ^ 2) ^ 3 = z := by
    rw [← pow_mul, show 2 * 3 = 5 + 1 by decide, pow_succ, hz, one_mul]
  have c : (z ^ 2) ^ 4 = z ^ 3 := by
    rw [← pow_mul, show 2 * 4 = 5 + 3 by decide, pow_add, hz, one_mul]
  have p : pulse A e (z ^ 2) w = pulse A e z w := by
    funext i
    rw [pulse, pulse, main, main, a, b, c]
    ring
  have q : signedPulse A e (z ^ 2) w = -signedPulse A e z w := by
    funext i
    rw [Pi.neg_apply, signedPulse, signedPulse, quadratic, quadratic, a, b, c]
    ring
  rw [stamp, stamp, record, record, p, q, invariant_neg, neg_sq, a, b, c]
  have order (i j k l : Residue) : j + l + i + k = i + j + k + l := by ac_rfl
  exact congrArg (Stamp.mk _ _) (order _ _ _ _)

theorem stamp_units (A : G → ℂ) (e : Fin 11 ≃ G) (w : ℂ)
    (hz : IsPrimitiveRoot z 5) (hy : IsPrimitiveRoot y 5) :
    stamp A e z w = stamp A e y w := by
  obtain ⟨i, hi, rfl⟩ := hz.eq_pow_of_pow_eq_one hy.pow_eq_one
  have two := stamp_square A e w hz.pow_eq_one
  have four := stamp_square A e w (letter_pow (j := 2) hz.pow_eq_one)
  have three := stamp_square A e w (letter_pow (j := 4) hz.pow_eq_one)
  rw [← pow_mul, show 2 * 2 = 4 from rfl] at four
  rw [← pow_mul, ← mod_power hz, show (4 * 2) % 5 = 3 from rfl] at three
  interval_cases i
  · exact (hy.ne_one (by decide) (pow_zero z)).elim
  · rw [pow_one]
  · exact two.symm
  · exact (three.trans (four.trans two)).symm
  exact (four.trans two).symm

theorem stamp_same (A : G → ℂ) (a : Clock e) (b : Clock f)
    (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3)
    (hy : IsPrimitiveRoot y 5) (hv : IsPrimitiveRoot v 3) :
    stamp A e z w = stamp A f y v := by
  rw [stamp_clock A z w a b]
  rcases cubic_choices hw hv with rfl | rfl
  · exact stamp_units A f _ hz hy
  have s : IsPrimitiveRoot (star z) 5 := by
    rw [star_eq_inv (by decide : 5 ≠ 0) hz.pow_eq_one]
    exact hz.inv
  exact (stamp_star A z w b).trans (stamp_units A f _ s hy)

theorem stamp_opposite {A B : G → ℂ} (u : Uniform A B) (a : Clock e) (b : Clock f)
    (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3)
    (hy : IsPrimitiveRoot y 5) (hv : IsPrimitiveRoot v 3) :
    Opposite (stamp A e z w) (stamp B f y v) := by
  rw [← stamp_same B a b hz hw hy hv]
  have p : invariant (pulse A e z w) + invariant (pulse B e z w) = 0 :=
    invariant_opposite fun i => main_add u (a.off i) hz.pow_eq_one hw.pow_eq_one
  have q : invariant (signedPulse A e z w) + invariant (signedPulse B e z w) = 0 :=
    invariant_opposite fun i => quadratic_add u (a.off i) hz.pow_eq_one hw.pow_eq_one
  have r (x : ℂ) (h : x ∈ roots 5) :
      invariant (single A e x w) + invariant (single B e x w) = 0 :=
    invariant_opposite fun i => delta_add u (a.off i) h hw.pow_eq_one
  simp only [Opposite, stamp, record]
  refine ⟨p, ?_, ?_⟩
  · rw [eq_neg_of_add_eq_zero_left q, neg_sq]
  linear_combination r z hz.pow_eq_one + r (z ^ 2) (letter_pow hz.pow_eq_one) +
    r (z ^ 3) (letter_pow hz.pow_eq_one) + r (z ^ 4) (letter_pow hz.pow_eq_one)

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
