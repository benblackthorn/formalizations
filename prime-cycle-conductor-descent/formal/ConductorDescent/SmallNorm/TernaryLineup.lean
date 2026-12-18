module

public import ConductorDescent.SmallNorm.TernarySpin

/-!
# Aligning the clocks and the cubic roots

If the second row uses the conjugate cubic root, reverse its
time unit. This conjugates all product phases and leaves the
coefficients of the exterior form unchanged.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Fin.CommRing

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {k : ℕ}
  {e : Fin 11 ≃ G} {z y w : ℂ}

theorem Uniform.swap (u : Uniform A B) : Uniform B A := by
  intro t ne a b eq q hq
  have perm (v : ℂ) : Ten.Fibre.pooled B A t v = Ten.Fibre.pooled A B t v := by
    rw [Ten.Fibre.pooled, Ten.Fibre.pooled]
    omega
  simp only [perm]
  exact u t ne a b eq q hq

private theorem pulse_square (A : G → ℂ) (e : Fin 11 ≃ G) (w : ℂ) (hz : z ^ 5 = 1) :
    pulse A e (z ^ 2) w = pulse A e z w := by
  have a : (z ^ 2) ^ 2 = z ^ 4 := by rw [← pow_mul]
  have b : (z ^ 2) ^ 3 = z := by
    rw [← pow_mul, show 2 * 3 = 5 + 1 by decide, pow_succ, hz, one_mul]
  have c : (z ^ 2) ^ 4 = z ^ 3 := by
    rw [← pow_mul, show 2 * 4 = 5 + 3 by decide, pow_add, hz, one_mul]
  funext i
  rw [pulse, pulse, main, main, a, b, c]
  ring

private theorem pulse_units (A : G → ℂ) (e : Fin 11 ≃ G) (w : ℂ)
    (hz : IsPrimitiveRoot z 5) (hy : IsPrimitiveRoot y 5) :
    pulse A e z w = pulse A e y w := by
  obtain ⟨i, hi, rfl⟩ := hz.eq_pow_of_pow_eq_one hy.pow_eq_one
  have two := pulse_square A e w hz.pow_eq_one
  have four := pulse_square A e w (letter_pow (j := 2) hz.pow_eq_one)
  have three := pulse_square A e w (letter_pow (j := 4) hz.pow_eq_one)
  rw [← pow_mul, show 2 * 2 = 4 from rfl] at four
  rw [← pow_mul, ← mod_power hz, show (4 * 2) % 5 = 3 from rfl] at three
  interval_cases i
  · exact (hy.ne_one (by decide) (pow_zero z)).elim
  · rw [pow_one]
  · exact two.symm
  · exact (three.trans (four.trans two)).symm
  exact (four.trans two).symm

/-- The ten values of one exterior form. -/
@[expose]
noncomputable def outward (A : G → ℂ) (e : Fin 11 ≃ G) (q z w : ℂ) (m : Mask) : Profile :=
  fun i => form A (e (lag i)) q z w m

/-- A simultaneous alignment for the principal and exterior comparisons. -/
structure Lineup (k : ℕ) (c : Candidate A) (d : Candidate B) (j : Fin 10) : Prop where
  first : Aligned (pulse A c.e c.z c.w) (pulse B d.e d.z d.w) j
  other : ∀ q ∈ roots k, q ^ 15 ≠ 1 → ∀ m : Mask, (∑ i, m i) = 0 →
    ∃ v ∈ roots k, v ^ 15 ≠ 1 ∧ ∃ z, IsPrimitiveRoot z 5 ∧
      Aligned (outward A c.e q c.z c.w m) (outward B d.e v z d.w m) j

theorem lineup (k : ℕ) (u : Uniform A B) (c : Candidate A) (d : Candidate B) :
    ∃ j, Lineup k c d j := by
  obtain ⟨j, time⟩ := c.clock.same d.clock
  have first (i : Fin 10) :=
    main_add u (c.clock.off i) c.fifth.pow_eq_one c.third.pow_eq_one
  rcases cubic_choices c.third d.third with eq | eq
  · refine ⟨j, ?_, ?_⟩
    · intro i
      rw [eq, pulse_units B d.e _ d.fifth c.fifth, pulse, pulse, ← time]
      exact first i
    intro q hq far m zero
    refine ⟨q, hq, far, c.z, c.fifth, ?_⟩
    intro i
    rw [eq, outward, outward, ← time]
    exact form_sum u (c.clock.off i) q c.fifth.pow_eq_one c.third.pow_eq_one zero
  have hz : IsPrimitiveRoot (star c.z) 5 := by
    rw [star_eq_inv (by decide : 5 ≠ 0) c.fifth.pow_eq_one]
    exact c.fifth.inv
  refine ⟨j + 5, ?_, ?_⟩
  · intro i
    rw [eq, pulse_units B d.e _ d.fifth hz, pulse, pulse, ← add_assoc,
      d.clock.negative, ← time, main_star]
    exact first i
  intro q hq far m zero
  have v : star q ∈ roots k := by
    change star q ^ k = 1
    rw [← star_pow, show q ^ k = 1 from hq, star_one]
  have ne : star q ^ 15 ≠ 1 := by
    rw [← star_pow]
    exact fun h => far (star_inj.mp (by simpa only [star_one] using h))
  refine ⟨star q, v, ne, star c.z, hz, ?_⟩
  intro i
  rw [eq, outward, outward, ← add_assoc, d.clock.negative, ← time, form_star]
  exact form_sum u (c.clock.off i) q c.fifth.pow_eq_one c.third.pow_eq_one zero

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
