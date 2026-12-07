/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Extension.GoodExtension

/-!
# Step 1 of the proof of Lemma 4.2: the periods of the integrand

Translating `θ` by a point of the period lattice `(π/2) · {m ∈ ℤ^k : ∑_a m_a even}` changes
each factor `cos(c_j · θ - i v_j)` by a sign. When one row of the sign matrix sums to `n`,
the other rows sum to `0` and `4 ∣ n`, these signs multiply to `1`.
-/

public section

namespace HadamardCount.PartialHadamard

private theorem complexCos_add_int_pi (z : ℂ) (r : ℤ) :
    Complex.cos (z + (r : ℂ) * (Real.pi : ℂ)) =
      (-1 : ℂ)^r * Complex.cos z := by
  rw [Complex.cos, Complex.cos]
  have hplus : (z + (r : ℂ) * (Real.pi : ℂ)) * Complex.I =
      z * Complex.I + (r : ℂ) * ((Real.pi : ℂ) * Complex.I) := by ring
  have hminus : -(z + (r : ℂ) * (Real.pi : ℂ)) * Complex.I =
      -z * Complex.I + (r : ℂ) * (-((Real.pi : ℂ) * Complex.I)) := by ring
  rw [hplus, hminus, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul,
    Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp
  ring

private theorem prod_int_negOne_powers {ι : Type*} (S : Finset ι) (u : ι → ℤ) :
    (∏ j ∈ S, (-1 : ℂ) ^ (u j)) = (-1 : ℂ) ^ (∑ j ∈ S, u j) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

/-- The integrand `∏_j cos(c_j · θ - i v_j)` is invariant under translation by every point of
the period lattice, for a sign matrix whose row `i₀` sums to `n` and whose other rows sum
to `0`, with `4 ∣ n`. These row sums hold when the first row is `1_n` and the other rows
are orthogonal to it. -/
theorem tilt_even_lattice_period {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (i₀ : Fin k)
    (hSign : IsSignMatrix k n A)
    (hRows : ∀ i : Fin k, ∑ j : Fin n, A i j = if i = i₀ then (n : ℤ) else 0)
    (h4 : 4 ∣ n) (m : Fin k → ℤ) (hm : Even (∑ i, m i))
    (v : Fin n → ℝ) (θ : Fin k → ℝ) :
    tiltIntegrand A v (fun i => θ i + (Real.pi / 2) * (m i : ℝ)) =
      tiltIntegrand A v θ := by
  classical
  have hcol (j : Fin n) : ∃ u : ℤ, ∑ i : Fin k, A i j * m i = 2 * u := by
    obtain ⟨r, hr⟩ := hm
    let l : Fin k → ℤ := fun i => if A i j = 1 then 0 else -m i
    use r + ∑ i, l i
    calc
      _ = ∑ i : Fin k, (m i + 2 * l i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rcases hSign i j with hi' | hi'
        · simp [l, hi']
        · simp [l, hi']; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hr]; ring
  choose u hu using hcol
  have hsum : ∑ j : Fin n, (∑ i : Fin k, A i j * m i) = (n : ℤ) * m i₀ := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hRows]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i hi hne
      simp [hne]
    · simp
  have hsu : 2 * ∑ j : Fin n, u j = (n : ℤ) * m i₀ := by
    rw [Finset.mul_sum]
    simp_rw [← hu]
    exact hsum
  have hev : Even (∑ j : Fin n, u j) := by
    obtain ⟨d, hd⟩ := h4
    use (d : ℤ) * m i₀
    have hcast : (n : ℤ) = 4 * (d : ℤ) := by exact_mod_cast hd
    rw [hcast] at hsu
    linarith
  have hphase (j : Fin n) :
      columnPhase A (fun i => θ i + (Real.pi / 2) * (m i : ℝ)) j =
        columnPhase A θ j + (u j : ℝ) * Real.pi := by
    have hu' : (∑ i : Fin k, (A i j : ℝ) * (m i : ℝ)) = 2 * (u j : ℝ) := by
      exact_mod_cast hu j
    unfold columnPhase
    simp_rw [mul_add, Finset.sum_add_distrib]
    have he :
        (∑ i : Fin k, (A i j : ℝ) * (Real.pi / 2 * (m i : ℝ))) =
          (Real.pi / 2) * ∑ i : Fin k, (A i j : ℝ) * (m i : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [he, hu']
    ring
  unfold tiltIntegrand
  simp_rw [hphase]
  calc
    _ = ∏ j : Fin n, (-1 : ℂ) ^ (u j) *
        Complex.cos ((columnPhase A θ j : ℂ) - Complex.I * (v j : ℂ)) := by
      apply Finset.prod_congr rfl
      intro j hj
      push_cast
      rw [show ((columnPhase A θ j : ℂ) + (u j : ℂ) * (Real.pi : ℂ)) -
        Complex.I * (v j : ℂ) =
          ((columnPhase A θ j : ℂ) - Complex.I * (v j : ℂ)) +
          (u j : ℂ) * (Real.pi : ℂ) by ring, complexCos_add_int_pi]
    _ = _ := by
      rw [Finset.prod_mul_distrib, prod_int_negOne_powers]
      obtain ⟨r, hr⟩ := hev
      rw [hr, show r + r = 2 * r by ring, zpow_mul]
      simp

end HadamardCount.PartialHadamard
