module

public import ConductorDescent.NineMotion.Middle.Coordinates
public import ConductorDescent.NineMotion.Middle.Normalize
public import ConductorDescent.Applications.PentagonReadback

/-!
# The fourteen skew coefficients

The last field stores the coefficient at lag one, where the value
two is allowed. The remaining thirteen fields hold ternary digits.
The ordinary word of all ones in base four represents zero skew.
-/

public section

namespace ConductorDescent.NineMotion.Middle

open Finset Pentagon.Binary

/-- Index of the lag in a word with its first coefficient stored last. -/
@[expose] def place (j : ℕ) := if j = 0 then 13 else j-1

/-- Inverse permutation. -/
@[expose] def source (i : ℕ) := if i = 13 then 0 else i+1

/-- Pack fourteen skew coefficients in two-bit fields, adding one to each. -/
@[expose] def key (v : Weights) : ℕ :=
  pack 2 (fun i => (skewPart v (source i) + 1).toNat) 14

/-- Recover skew coefficient i from key t by removing its offset. -/
@[expose] def slope (t i : ℕ) : ℤ := (piece t (2*place i) 2 : ℤ) - 1

theorem key_inj {s t : ℕ} (hs : s < 2^28) (ht : t < 2^28)
    (he : ∀ i < 14, slope s i = slope t i) : s = t := by
  have hh : ∀ i < 14, piece s (i*2) 2 = piece t (i*2) 2 := by
    intro i hi
    have hj : source i < 14 := by rw [source]; split <;> omega
    have hk : 2*place (source i) = i*2 := by
      by_cases hh : i = 13
      · subst i
        rfl
      simp [source, place, hh, Nat.mul_comm]
    have := he _ hj
    rw [slope,slope,hk] at this
    omega
  have hu := pack_congr (w := 2) hh
  rwa [pack_piece (n := 14) (by decide) hs,pack_piece (n := 14) (by decide) ht] at hu

variable {v : Weights} {m : ℤ}

theorem extreme (h : Conditions m v) (hn : Normal v) :
    0 ≤ skewPart v 0 ∧ skewPart v 0 ≤ 2 :=
  ⟨by simpa only [neg_zero,sub_self] using hn.greatest 0, h.skew _⟩

theorem small_slope (h : Conditions m v) (hn : Normal v) {i : ℕ} (hp : 0 < i) (hi : i < 14) :
    -1 ≤ skewPart v i ∧ skewPart v i ≤ 1 := by
  have h1 : ∀ j, v j - v (-j) = 2 → j = lag 0 := by
    intro j hj
    exact h.unique j (lag 0) hj (show skewPart v 0 = 2 from by
      have := hn.greatest j
      have := extreme h hn
      omega)
  have hl : lag i ≠ lag 0 ∧ -lag i ≠ lag 0 := by
    have he : ∀ j : Fin 14, 0 < j.val → lag j ≠ lag 0 ∧ -lag j ≠ lag 0 := by decide
    exact he ⟨i,hi⟩ hp
  have ha := h.skew (lag i)
  have hb := h.skew (-lag i)
  have hx := mt (h1 (lag i)) hl.1
  have hy := mt (h1 (-lag i)) hl.2
  rw [neg_neg] at hy hb
  unfold skewPart
  omega

private theorem width_key (h : Conditions m v) (hn : Normal v) (i : ℕ) (hi : i < 14) :
    -1 ≤ skewPart v i ∧ skewPart v i ≤ 2 := by
  by_cases hz : i=0
  · subst i
    have := extreme h hn
    omega
  have := small_slope h hn (by omega : 0 < i) hi
  omega

private theorem fits_key (h : Conditions m v) (hn : Normal v) (i : ℕ) (hi : i < 14) :
    (skewPart v (source i) + 1).toNat < 2^2 := by
  have := width_key h hn (source i) (by rw [source]; split <;> omega)
  omega

theorem key_bound (h : Conditions m v) (hn : Normal v) : key v < 2^28 :=
  pack_lt (w := 2) (by decide) (fits_key h hn)

theorem read_key (h : Conditions m v) (hn : Normal v) {i : ℕ} (hi : i < 14) :
    slope (key v) i = skewPart v i := by
  have hp : place i < 14 := by rw [place]; split <;> omega
  have hs : source (place i) = i := by
    simp only [source, place]
    split_ifs <;> omega
  have := width_key h hn i hi
  rw [slope,key,Nat.mul_comm 2,piece_pack (by decide) (fits_key h hn) hp,hs]
  omega

theorem step (h : Conditions m v) {i : ℕ} (hi : i < 14) :
    ∃ r : ℕ, r < 6 ∧ shifted v i = |skewPart v i| + 2 * r := by
  have hh : 0 ≤ 512 * charges v - fee v i := by
    rw [charges,fee,mul_sum,← sum_sub_distrib]
    refine sum_nonneg fun j hj => ?_
    rw [← sub_mul]
    have ht : ∀ i j : Fin 14, multiplier i j ≤ 512 := by decide +kernel
    exact mul_nonneg (sub_nonneg.mpr (ht ⟨i,hi⟩ ⟨j,mem_range.mp hj⟩)) (abs_nonneg _)
  have ha := (intervals h hi).2
  have ht := h.total
  have hx := h.lower (lag i)
  have hy := h.lower (-lag i)
  have hm : m ≤ 25 := by unfold inventory at ht; omega
  rw [shifted, evenPart] at ha ⊢
  rw [skewPart]
  by_cases he : 0 ≤ v (lag i) - v (-lag i)
  · rw [abs_of_nonneg he]
    exact ⟨(v (-lag i) + 2).toNat, by omega, by omega⟩
  rw [abs_of_nonpos (le_of_not_ge he)]
  exact ⟨(v (lag i) + 2).toNat, by omega, by omega⟩

end ConductorDescent.NineMotion.Middle
