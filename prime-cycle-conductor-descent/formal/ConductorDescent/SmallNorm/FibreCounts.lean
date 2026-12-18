module

public import ConductorDescent.SmallNorm.FibreFirst

/-!
# Reading the remaining histogram

At each point, the unused sites give a histogram of symbols.
Its four-bit fields are exact because the word has length ten.
The twelve-bit field of a class changes as soon as any one
of its three symbols has been used.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

open Finset

variable {k n : ℕ} {t : Fin 18} {H : ℕ → ℂ} {U : Fin 10 → ℂ} {W : Fin 10 → ℕ}

/-- Histogram for the sites still to be visited. -/
@[expose]
def remain (W : Fin 10 → ℕ) (n : ℕ) : ℕ :=
  ∑ i, if n ≤ i.val then 16 ^ W i else 0

private def sites (W : Fin 10 → ℕ) (n x : ℕ) : Finset (Fin 10) :=
  univ.filter fun i => n ≤ i.val ∧ W i = x

theorem remain_start (a : Encoding k t U W H) : remain W 0 = (seed t).counts := by
  rw [← histogram, ← a.bag, Multiset.map_map]
  simp [remain, Finset.sum]

theorem remain_next (W : Fin 10 → ℕ) (i : Fin 10) :
    remain W i.val - 16 ^ W i = remain W (i.val + 1) := by
  have step : remain W i.val = remain W (i.val + 1) + 16 ^ W i := by
    conv_rhs => rw [← Fintype.sum_ite_eq i (fun j => 16 ^ W j)]
    rw [remain, remain, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split_ifs <;> omega
  rw [step, Nat.add_sub_cancel]

private theorem place (a : Encoding k t U W H) (n : ℕ) (i : Fin 10) :
    Time.digit (remain W n) (W i) = (sites W n (W i)).card := by
  have low (j : Fin 10) : W j < 12 := by
    have := a.small j
    have := a.bases.bound
    omega
  let f := fun x : Fin 12 => (sites W n x.val).card
  have small (x : Fin 12) : f x < 16 :=
    lt_of_le_of_lt (card_filter_le _ _) (by simp)
  have eq : remain W n = number 16 f := by
    simp only [number, f, sites, card_filter, mul_sum, remain]
    rw [sum_comm (s := (univ : Finset (Fin 12)))]
    apply sum_congr rfl
    intro j _
    let u : Fin 12 := ⟨_, low j⟩
    have test (x : Fin 12) : W j = x.val ↔ u = x :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    by_cases h : n ≤ j.val
    · simp only [h, ite_true, true_and, test, mul_ite, mul_one, mul_zero,
        Fintype.sum_ite_eq]
      rfl
    simp [h]
  rw [Time.digit, eq, Nat.shiftRight_eq_div_pow, pow_mul]
  exact read_number small ⟨_, low i⟩

private theorem piece_at (r x : ℕ) :
    Time.digit (piece r (x / 3)) (x % 3) = Time.digit r x := by
  simp only [Time.digit, piece, Nat.shiftRight_eq_div_pow]
  rw [show 4 * x = 12 * (x / 3) + 4 * (x % 3) by omega, pow_add, ← Nat.div_div_eq_div_mul]
  have cases : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases cases with h | h | h <;> rw [h] <;> norm_num <;> omega

private theorem changed (a : Encoding k t U W H) {i j : Fin 10} (before : j.val < i.val) :
    piece (seed t).counts (W j / 3) ≠ piece (remain W i.val) (W j / 3) := by
  intro same
  rw [← remain_start a] at same
  have counts := congrArg (fun x => Time.digit x (W j % 3)) same
  simp only [piece_at, place a] at counts
  have sub : sites W i.val (W j) ⊂ sites W 0 (W j) := by
    constructor
    · exact fun u hu => mem_filter.mpr
        ⟨mem_univ _, Nat.zero_le _, (mem_filter.mp hu).2.2⟩
    intro le
    have hit : j ∈ sites W 0 (W j) :=
      mem_filter.mpr ⟨mem_univ _, Nat.zero_le _, rfl⟩
    exact before.not_ge (mem_filter.mp (le hit)).2.1
  exact (card_lt_card sub).ne counts.symm

theorem admitted (a : Encoding k t U W H) (o : Ordered t W) (i : Fin 10) :
    W i ∈ possible (seed t) (remain W i.val) := by
  have digit : Time.digit (remain W i.val) (W i) ≠ 0 := by
    rw [place a]
    exact card_ne_zero.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, le_rfl, rfl⟩⟩
  have low := a.small i
  have bound := a.bases.bound
  rw [possible, List.mem_filter]
  refine ⟨by simp; omega, ?_⟩
  simp only [step, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  refine ⟨⟨digit, ?_⟩, ?_⟩
  · by_cases none : W i % 3 = 0
    · exact .inl (.inl none)
    by_cases rot : (seed t).rotate.testBit (W i / 3) = true
    · obtain ⟨j, hj, eq⟩ := o.residue i rot none
      rw [← eq]
      exact .inr (changed a hj)
    exact .inl (.inr (Bool.eq_false_iff.mpr rot))
  by_cases rep : (seed t).repeated.testBit (W i / 3) = true
  · obtain ⟨j, hj, eq⟩ := o.previous i rep
    rw [← eq]
    exact .inr (changed a hj)
  exact .inl (Bool.eq_false_iff.mpr rep)

end ConductorDescent.SmallNorm.Time.Ten.Fibre
