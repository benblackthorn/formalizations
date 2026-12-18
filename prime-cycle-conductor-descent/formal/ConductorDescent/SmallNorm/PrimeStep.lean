module

public import ConductorDescent.SmallNorm.PrimeSlices
import ConductorDescent.SmallNorm.IntegralSums
import ConductorDescent.SmallNorm.RelativePowers
import ConductorDescent.SmallNorm.SliceEnergy
import ConductorDescent.SmallNorm.TwoTerms
import ConductorDescent.SmallNorm.UnequalPairs

/-!
# Removing one prime from a sum of squared modulus two

Subtract a most frequent coefficient from all the slices. When there are
at most two exceptions, only one can remain. Three exceptions occur only
at seven, where their common difference has squared modulus one.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {m r : ℕ} {z : ℂ}

private theorem center (hr : r.Prime) (c : Fin r → ℂ) (i : Fin r)
    {t : ℕ} (ht : 0 < t) (lt : t < r) :
    wave (fun j => c j - c i) (root r ^ t) = wave c (root r ^ t) := by
  have cop := (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht lt)).symm
  have zero := ((root_primitive r hr.ne_zero).pow_of_coprime _ cop).geom_sum_eq_zero hr.one_lt
  rw [← Fin.sum_univ_eq_sum_range] at zero
  simp only [wave, sub_mul, sum_sub_distrib, ← mul_sum, zero, mul_zero, sub_zero]

private theorem two_exceptions (hr : r.Prime) (lo : 7 ≤ r) (hm : 0 < m)
    {c : Fin r → ℂ} (hc : ∀ i, c i ∈ AddSubgroup.closure (roots m))
    (eq : wave c (root r) = z) (powers : ∀ t : ℕ, 0 < t → t < r →
      wave c (root r ^ t) * star (wave c (root r ^ t)) = 2) (i : Fin r)
    (few : (univ.filter fun j => c i ≠ c j).card ≤ 2) :
    ∃ a ∈ roots (r * m), ∃ b ∈ AddSubgroup.closure (roots m), z = a * b ∧ b * star b = 2 := by
  let d := fun j => c j - c i
  have size : (univ.filter fun j => d j ≠ 0).card ≤ 2 := by
    apply (card_le_card ?_).trans few
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (sub_ne_zero.mp (mem_filter.mp hj).2).symm⟩
  have power (t : ℕ) (ht : 0 < t) (lt : t ≤ 3) :
      wave d (root r ^ t) * star (wave d (root r ^ t)) = 2 := by
    have tr : t < r := by omega
    rw [show wave d (root r ^ t) = wave c (root r ^ t) from center hr c i ht tr]
    exact powers t ht tr
  have hβ := root_primitive r hr.ne_zero
  obtain ⟨j, one⟩ := single_slice (hr.odd_iff.mpr (by omega)) hβ size power
  have w : wave d (root r) = z := by
    simpa only [pow_one, eq] using center hr c i (by decide : 0 < 1) hr.one_lt
  have two : z * star z = 2 := by simpa only [pow_one, w] using power 1 (by decide) (by decide)
  have form := (w.symm.trans (one (root r))).trans (mul_comm _ _)
  have a := letter_of_dvd (Nat.dvd_mul_right r m) (letter_pow (j := j.val) hβ.pow_eq_one)
  exact ⟨_, a, d j, sub_mem (hc j) (hc i), form, drop_phase (Nat.mul_pos hr.pos hm) a form two⟩

private theorem triple_energy (S : Finset (Fin 7)) (size : S.card = 3)
    {c : Fin 7 → ℂ} {u d : ℂ} (form : ∀ j, c j = u + if j ∈ S then d else 0)
    (total : (∑ i, ∑ j, (c i - c j) * star (c i - c j)) = 24) : d * star d = 1 := by
  have rest : Sᶜ.card = 4 := by rw [card_compl, Fintype.card_fin, size]
  have cost (i : Fin 7) : (∑ j, (c i - c j) * star (c i - c j)) =
      if i ∈ S then 4 * (d * star d) else 3 * (d * star d) := by
    rw [← sum_add_sum_compl S]
    have left := sum_congr (s₁ := S) rfl
      (show ∀ j ∈ S, (c i - c j) * star (c i - c j) =
        (c i - (u + d)) * star (c i - (u + d)) from
          fun j hj => by rw [form j, ite_eq_left hj])
    have right := sum_congr (s₁ := Sᶜ) rfl
      (show ∀ j ∈ Sᶜ, (c i - c j) * star (c i - c j) = (c i - u) * star (c i - u) from
        fun j hj => by rw [form j, ite_eq_right (mem_compl.mp hj), add_zero])
    rw [left, right, sum_const, sum_const, size, rest, form i]
    split <;> simp
  simp_rw [cost] at total
  rw [sum_ite, show univ.filter (· ∈ S) = S by ext; simp,
    show univ.filter (· ∉ S) = Sᶜ by ext; simp,
    sum_const, sum_const, size, rest, nsmul_eq_mul, nsmul_eq_mul] at total
  linear_combination total / 24

private theorem three_exceptions {c : Fin 7 → ℂ}
    (hc : ∀ i, c i ∈ AddSubgroup.closure (roots m)) (eq : wave c (root 7) = z)
    (total : (∑ i, ∑ j, (c i - c j) * star (c i - c j)) = 24)
    (i : Fin 7) (size : (univ.filter fun j => c i ≠ c j).card = 3)
    (same : ∀ j ∈ univ.filter (fun j => c i ≠ c j),
      ∀ k ∈ univ.filter (fun k => c i ≠ c k), c j = c k) :
    ∃ S : Finset (Fin 7), S.card = 3 ∧ ∃ d ∈ AddSubgroup.closure (roots m),
      d * star d = 1 ∧ z = d * ∑ j ∈ S, root 7 ^ j.val := by
  let S := univ.filter fun j => c i ≠ c j
  obtain ⟨k, hk⟩ := card_pos.mp (show 0 < S.card by rw [show S.card = 3 from size]; decide)
  let d := c k - c i
  have form (j) : c j = c i + if j ∈ S then d else 0 := by
    by_cases h : j ∈ S
    · rw [ite_eq_left h, same j h k hk]
      dsimp only [d]
      ring
    have e : c i = c j := by simpa [S] using h
    rw [ite_eq_right h, add_zero, e]
  refine ⟨S, size, d, sub_mem (hc k) (hc i), triple_energy S size form total, ?_⟩
  have w := center (by decide : Nat.Prime 7) c i (by decide : 0 < 1) (by decide)
  rw [pow_one, eq] at w
  rw [← w, wave, ← sum_filter_of_ne (p := fun j => c i ≠ c j) (fun j _ h =>
    (sub_ne_zero.mp (left_ne_zero_of_mul h)).symm), mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [form j, ite_eq_left hj, add_sub_cancel_left]

/-- A repeated odd prime, or a prime at least seven, can be removed up to phase
unless three distinct seventh roots remain with a common unit coefficient. -/
theorem prime_step (hr : r.Prime) (ho : Odd r) (hm : 0 < m)
    (use : r ∣ m ∨ 7 ≤ r) (hz : z ∈ AddSubgroup.closure (roots (r * m)))
    (two : z * star z = 2) :
    (∃ a ∈ roots (r * m), ∃ b ∈ AddSubgroup.closure (roots m), z = a * b ∧ b * star b = 2) ∨
    (r = 7 ∧ ∃ S : Finset (Fin 7), S.card = 3 ∧ ∃ d ∈ AddSubgroup.closure (roots m),
      d * star d = 1 ∧ z = d * ∑ j ∈ S, root 7 ^ j.val) := by
  by_cases dv : r ∣ m
  · exact .inl (repeated_drop ho hm dv hz two)
  have lo := use.resolve_left dv
  obtain ⟨c, hc, eq, powers⟩ := simple_powers hr hm (hr.coprime_iff_not_dvd.mpr dv) hz two
  have total := simple_energy hr.pos (root_primitive r hr.ne_zero) powers
  let diff := fun ij : Fin r × Fin r => c ij.1 - c ij.2
  have count := support_bound hm diff (fun ij => sub_mem (hc ij.1) (hc ij.2))
    (n := 4 * (r - 1)) (by rw [Fintype.sum_prod_type]; exact total)
  have bound : (∑ i, (univ.filter fun j => c i ≠ c j).card) ≤ 4 * (r - 1) := by
    simpa only [card_filter, Fintype.sum_prod_type, diff, sub_ne_zero] using count
  obtain ⟨i, few | ⟨rfl, size, same⟩⟩ := few_exceptions lo c bound
  · exact .inl (two_exceptions hr lo hm hc eq powers i few)
  exact .inr ⟨rfl, three_exceptions hc eq (total.trans (by norm_num)) i size same⟩

end ConductorDescent.SmallNorm
