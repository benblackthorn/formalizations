module

public import ConductorDescent.SmallNorm.ElevenTimes
public import ConductorDescent.SmallNorm.FifthShortage
import ConductorDescent.SmallNorm.BlockLabels
import ConductorDescent.SmallNorm.LagWeights
import ConductorDescent.SmallNorm.Generators

/-!
# Excluding the remaining heptad words

Each weight on the 21st roots has range from minus two to one.
Extend it with opposite sign on one other fifth coordinate. The
four extensions all give the same companion score. Thus at least
eight units must be supplied by the first row for each extension.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven

open Boundary Finset ConductorDescent.Interval

universe u

variable {G : Type u} [CommGroup G] [Fintype G] {A B : G → ℂ} {k : ℕ} {ξ : ℂ}
  {W : Fin 11 → ℕ} {t : Fin 11 ≃ G}

/-- One shift and 21 two-bit fields per numbered word. -/
private def test : Fin 27 → ℕ × ℕ :=
  ![(2, 0x30200440ecf), (4, 0x20b03d0100f), (2, 0x31b0390000f),
    (4, 0x20300801dcf), (4, 0x303c1b00903), (1, 0x3e0000bc1d),
    (3, 0x313c0700d03), (5, 0x307c3e08001), (3, 0x310007c0d0f),
    (3, 0x300006c0e4f), (4, 0x30703d0004f), (4, 0x302c0740e03),
    (5, 0x23b00101c0f), (4, 0x23b00101c0f), (1, 0x1b00903c0f),
    (2, 0x302c0740e03), (4, 0x300006c0e4f), (1, 0x600e43c0f),
    (1, 0x300004c8ecd), (3, 0x30743e0000b), (3, 0x310007c0d0f),
    (5, 0x300407c0e0b), (3, 0x30301020bc7), (3, 0x39fc0000603),
    (4, 0x11ccb00c23), (3, 0x3f000360027), (1, 0x10007331333)]

private def next (j : Fin 27) (i : Fin 11) : Fin 11 :=
  ⟨(i.val + (test j).1) % 11, Nat.mod_lt _ (by decide)⟩

private def weight (j : Fin 27) (c : Fin 4) (i : ℕ) : ℤ :=
  let w : ℤ := 1 - ((test j).2 >>> (2 * (i % 21))) % 4
  if i % 5 = 0 then w else if i % 5 = c.val + 1 then -w else 0

private def Valid (j : Fin 27) : Prop := ∀ c, IntegralTest (weight j c) ∧
    lagScore (weight j c) (observed j) (next j) ≤ -8 ∧
    ∀ i : Fin 105, weight j c i.val ≤ (if i.val % 5 = 0 then 1 else 0) +
      2 * (if i.val % 5 = c.val + 1 then 1 else 0)

private theorem batch0 : ∀ j : Fin 9, Valid ⟨9 * 0 + j.val, by omega⟩ := by
  intro j
  fin_cases j <;> unfold Valid IntegralTest <;> decide +kernel

private theorem batch1 : ∀ j : Fin 9, Valid ⟨9 * 1 + j.val, by omega⟩ := by
  intro j
  fin_cases j <;> unfold Valid IntegralTest <;> decide +kernel

private theorem batch2 : ∀ j : Fin 9, Valid ⟨9 * 2 + j.val, by omega⟩ := by
  intro j
  fin_cases j <;> unfold Valid IntegralTest <;> decide +kernel

private theorem valid (j) : Valid j := by
  fin_cases j
  · exact batch0 0
  · exact batch0 1
  · exact batch0 2
  · exact batch0 3
  · exact batch0 4
  · exact batch0 5
  · exact batch0 6
  · exact batch0 7
  · exact batch0 8
  · exact batch1 0
  · exact batch1 1
  · exact batch1 2
  · exact batch1 3
  · exact batch1 4
  · exact batch1 5
  · exact batch1 6
  · exact batch1 7
  · exact batch1 8
  · exact batch2 0
  · exact batch2 1
  · exact batch2 2
  · exact batch2 3
  · exact batch2 4
  · exact batch2 5
  · exact batch2 6
  · exact batch2 7
  · exact batch2 8

private theorem shift : ∀ j, Shift Fin.val (next j) (test j).1 ∧ ∀ i, observed j i < 105 := by
  unfold Shift
  decide +kernel

private theorem pointwise (h : IsPrimitiveRoot ξ 105) (j : Fin 27) (c : Fin 4) (x : ℂ) :
    value ξ (weight j c) x ≤ (if x ^ 21 = 1 then 1 else 0) +
      2 * (if x ^ 21 = (ξ ^ 21) ^ (c.val + 1) then 1 else 0) := by
  by_cases base : x ^ 105 = 1
  · obtain ⟨i, lo, rfl⟩ := h.eq_pow_of_pow_eq_one base
    rw [value_power h, Nat.mod_eq_of_lt lo, pow_right_comm]
    have ht := h.pow (by decide) (by decide : 105 = 21 * 5)
    have bound := (valid j c).2.2 ⟨i, lo⟩
    dsimp only at bound
    have one (e : i % 5 = 0) : (ξ ^ 21) ^ i = 1 := by rw [← mod_power ht i, e, pow_zero]
    have same (e : i % 5 = c.val + 1) : (ξ ^ 21) ^ i = (ξ ^ 21) ^ (c.val + 1) := by
      rw [← mod_power ht i, e]
    split_ifs at * <;> first | omega | grind
  rw [((valid j c).1.weight h).1 x base]
  split_ifs <;> decide

private theorem score (h : IsPrimitiveRoot ξ 105) (j : Fin 27) (c : Fin 4) (g : G)
    (eq : (∑ y, value ξ (weight j c) (A y * star (A (y * g)))) +
      lagScore (weight j c) (observed j) (next j) = 0) :
    8 ≤ powerCount 21 1 (products g A) +
      2 * powerCount 21 ((ξ ^ 21) ^ (c.val + 1)) (products g A) := by
  have low : 8 ≤ ∑ y, value ξ (weight j c) (A y * star (A (y * g))) := by
    have := (valid j c).2.1
    omega
  have le := low.trans (sum_le_sum (fun y _ => pointwise h j c (A y * star (A (y * g)))))
  rw [sum_add_distrib, ← mul_sum] at le
  rw [products, powerCount_row, powerCount_row]
  exact_mod_cast le

private theorem terminal (ho : Odd k) (size : Fintype.card G = 11)
    (pair : (A, B) ∈ legendrePairs k G) (first : Three k 3 3 5 (rowBag A))
    (h : IsPrimitiveRoot ξ 105) (j : Fin 27)
    (word : ∀ i, B (t i) = ξ ^ observed j i)
    (num : Numbered t 0 1 (Equiv.refl _)) : False := by
  have left := first.labels (by decide : Nat.Prime 3) (by decide) (by decide)
    (by decide : 3 ∣ 105) (by decide) (by decide)
  obtain ⟨step, bound⟩ := shift j
  have ne := (shifted num step).1
  apply fifth_lag_shortage ho.pos pair.1 size ne first
  intro z hz nz
  obtain ⟨i, lo, rfl⟩ := (h.pow (by decide) (by decide : 105 = 21 * 5)).eq_pow_of_pow_eq_one hz
  obtain _ | i := i
  · exact (nz (pow_zero _)).elim
  let c : Fin 4 := ⟨i, by omega⟩
  exact score h j c _ (weighted_lag ho pair left h word bound num step (valid j c).1)

theorem heptad_excluded (ho : Odd k) (size : Fintype.card G = 11)
    (pair : (A, B) ∈ legendrePairs k G) (first : Three k 3 3 5 (rowBag A))
    (h : IsPrimitiveRoot ξ 105) (live : Survives W) (sys : Equations heptad W t)
    (word : ∀ i, B (t i) = ξ ^ W i) : False := by
  obtain ⟨x, num, j, eq⟩ := observed_times sys live
  let u := x.symm.trans t
  have read (i) : B (u i) = ξ ^ observed j i := by
    obtain ⟨i, rfl⟩ := x.surjective i
    simp only [u, Equiv.trans_apply, Equiv.symm_apply_apply, word, eq]
  apply terminal ho size pair first h j read
  have zero : u 0 = t 4 := by
    rw [← show x 4 = 0 from Fin.ext num.origin]
    simp [u]
  have one : u 1 = t 5 := by
    rw [← show x 5 = 1 from Fin.ext (num.unit (by decide))]
    simp [u]
  exact ⟨by rw [one, zero, num.1], fun i => by
    obtain ⟨i, rfl⟩ := x.surjective i
    rw [one, zero]
    simpa only [u, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.refl_apply] using num.2 i⟩

end ConductorDescent.SmallNorm.Time.Eleven
