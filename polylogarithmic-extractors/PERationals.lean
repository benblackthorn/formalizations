module

public import PELargest

public section
noncomputable section

/-! # One-sided transfers at an optimal allocation -/

section

open Classical

namespace PolylogExtractors

namespace Poisson

open Real

/-- The mass at a fixed index decreases to the right of that index. -/
theorem mass_decreasing {j : ℕ} {x y : ℝ} (hj : (j:ℝ) ≤ x) (hx : 0 < x)
    (h : x ≤ y) : pois y j ≤ pois x j := by
  have hy := hx.trans_le h
  rw [← log_le_log_iff (mass_pos hy _) (mass_pos hx _), log_mass hy, log_mass hx]
  have ht := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne', show y / x - 1 = (y - x)/x by rw [sub_div, div_self hx.ne'],
    le_div_iff₀ hx] at ht
  nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr
    (log_le_log hx h))]

/-- Strict decrease of the derivative on each open piece. -/
theorem slope_falls {j : ℕ} {x y : ℝ} (hl : ↑j < x) (hr : y < ↑j + 1)
    (hxy : x < y) : slope j y < slope j x := by
  have hx := (Nat.cast_nonneg _).trans_lt hl
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (mass_decreasing hl.le hx hxy.le) (sub_nonneg.mpr hr.le))
    (mul_lt_mul_of_pos_right (by linarith) (mass_pos hx j))

/-- Formula for the marginal in the interior, with the right derivative
    convention at the left endpoint. -/
theorem marginal_piece {j : ℕ} {x : ℝ} (hl : ↑j ≤ x) (hr : x < ↑j + 1) :
    marginal x = slope j x := by
  rw [marginal, (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hl)).2 ⟨hl, hr⟩, slope]
  ring

/-- Strict decrease of the marginal on each open piece. -/
theorem marginal_falls {j : ℕ} {x y : ℝ} (hl : ↑j < x) (hr : y < ↑j + 1)
    (hxy : x < y) : marginal y < marginal x := by
  rw [marginal_piece (hl.trans hxy).le hr, marginal_piece hl.le (hxy.trans hr)]
  exact slope_falls hl hr hxy

theorem right_deriv {f : ℝ → ℝ} {v δ : ℝ} (hd : HasDerivAt f v 0) (hp : 0 < δ)
    (h : ∀ t, 0 < t → t < δ → f t ≤ f 0) : v ≤ 0 := by
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT hp] with t ht
  simp only [zero_add, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (sub_nonpos.mpr (h t ht.1 ht.2))

variable {J : ℕ} {a : ℝ} {z : Fin J → ℝ}

/-- Left marginal at a positive donor bounds every other right marginal. -/
theorem one_sided (h : Best loss a z) {i j : Fin J} (hij : i ≠ j) {m n : ℕ}
    (hi : ↑m < z i) (hi' : z i ≤ ↑m + 1) (hj : ↑n ≤ z j) (hj' : z j < ↑n + 1) :
    slope n (z j) ≤ slope m (z i) := by
  let f := fun t : ℝ => pieceFn m (z i - t) + pieceFn n (z j + t)
  have hd : HasDerivAt f (slope m (z i) * (-1) + slope n (z j) * 1) 0 := by
    have h1 := (deriv_piece m (z i - 0)).comp (0:ℝ) ((hasDerivAt_id' 0).const_sub (z i))
    have h2 := (deriv_piece n (z j + 0)).comp (0:ℝ) ((hasDerivAt_id' 0).const_add (z j))
    simpa only [f, sub_zero, add_zero, Function.comp_def] using h1.fun_add h2
  have hp := lt_min (sub_pos.mpr hi) (sub_pos.mpr hj')
  have hu : ∀ t, 0 < t → t < min (z i - ↑m) (↑n + 1 - z j) → f t ≤ f 0 := by
    intro t ht ht'
    obtain ⟨hu,hv⟩ := lt_min_iff.mp ht'
    have he := exchange h hij ht.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
    rw [piece (show ↑m ≤ z i - t by linarith) (by linarith),
      piece (show ↑n ≤ z j + t by linarith) (by linarith),
      piece hi.le hi', piece hj hj'.le] at he
    simp only [f, sub_zero, add_zero]
    exact he
  linarith [right_deriv hd hp hu]

/-- A positive integer cannot occur in a maximizing allocation of length at least two. -/
theorem not_integer (h : Best loss a z) (hJ : 2 ≤ J) (i : Fin J) (m : ℕ) :
    z i ≠ ↑m + 1 := by
  intro hi
  have : Nontrivial (Fin J) := Fin.nontrivial_iff_two_le.mpr hJ
  obtain ⟨j,hj⟩ := exists_ne i
  have h0 := h.1.1 j
  have hl := Nat.floor_le h0
  have hr := Nat.lt_floor_add_one (z j)
  have he := one_sided h hj.symm (show ↑m < z i by linarith) hi.le hl hr
  have hp : 0 < pois (z j) ⌊z j⌋₊ := by
    rcases h0.eq_or_lt with hz | hz
    · simp [← hz, pois]
    exact mass_pos hz _
  have hs : 0 < slope ⌊z j⌋₊ (z j) := mul_pos (sub_pos.mpr hr) hp
  have ht : slope m (z i) = 0 := by rw [hi, slope, sub_self, zero_mul]
  rw [ht] at he
  exact hs.not_ge he

/-- The fractional part of every positive maximizing coordinate is nonzero. -/
theorem above_floor (h : Best loss a z) (hJ : 2 ≤ J) {i : Fin J} (hi : 0 < z i) :
    ↑⌊z i⌋₊ < z i := by
  rcases (Nat.floor_le hi.le).eq_or_lt with he | he
  · have hne := not_integer h hJ i
    generalize ⌊z i⌋₊ = n at he
    cases n with
    | zero => simp at he; linarith
    | succ n => exact False.elim (hne n (by simpa using he.symm))
  exact he

/-- Zero cannot occur either. It would have marginal one. -/
theorem positive_alloc (h : Best loss a z) (hJ : 2 ≤ J) (ha : 0 < a) (i : Fin J) :
    0 < z i := by
  rcases (h.1.1 i).eq_or_lt with hi | hi
  · obtain ⟨j,hj⟩ := exists_above h.1 (show z i < a by linarith)
    have hne : j ≠ i := by rintro rfl; linarith
    have hl := above_floor h hJ (ha.trans hj)
    have hr := Nat.lt_floor_add_one (z j)
    have he := one_sided h hne hl hr.le (show ↑(0:ℕ) ≤ z i by simp [← hi])
      (by simp [← hi])
    rw [← hi, show slope 0 0 = 1 by simp [slope, pois]] at he
    exact False.elim ((slope_bounds hl hr).2.not_ge he)
  exact hi

/-- At a maximum all marginals are equal. -/
theorem stationary (h : Best loss a z) (hJ : 2 ≤ J) (ha : 0 < a) (i j : Fin J) :
    marginal (z i) = marginal (z j) := by
  by_cases hij : i = j
  · rw [hij]
  have hi := above_floor h hJ (positive_alloc h hJ ha i)
  have hj := above_floor h hJ (positive_alloc h hJ ha j)
  have hi' := Nat.lt_floor_add_one (z i)
  have hj' := Nat.lt_floor_add_one (z j)
  rw [marginal_piece hi.le hi', marginal_piece hj.le hj']
  exact le_antisymm (one_sided h (Ne.symm hij) hj hj'.le hi.le hi')
    (one_sided h hij hi hi'.le hj.le hj')

end Poisson
end PolylogExtractors

end

/-! ## Two neighboring levels and unique contact at a fixed proportion -/

section

open Classical

namespace PolylogExtractors

namespace Poisson

open Real

variable {J m : ℕ} {z : Fin J → ℝ}

/-- Contact with two distinct levels forces a strictly interior fraction. -/
theorem proportion {a q x y : ℝ} (h : Contact a q x y) : 0 < q ∧ q < 1 := by
  obtain ⟨_,hx,hy,_,he,_⟩ := h
  constructor
  · by_contra! hq
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hq (sub_nonneg.mpr (hx.trans hy).le)]
  by_contra! hq
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr (hx.trans hy).le)]

private theorem ordered_contact {q x y x' y' : ℝ} (h : Contact (m+1:ℝ) q x y)
    (h' : Contact (m+1:ℝ) q x' y') : x' ≤ x := by
  by_contra! hlt
  obtain ⟨hq,hq'⟩ := proportion h
  obtain ⟨hx,hx',hy,hy',he,hd⟩ := h
  obtain ⟨_,hx'',hy'',_,he',hd'⟩ := h'
  have hg := mul_lt_mul_of_pos_left hlt hq
  have hly : y' < y := by
    by_contra! hle
    linarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hq'.le)]
  have h1 := marginal_falls (show (m:ℝ) < x by linarith) hx'' hlt
  have h2 := marginal_falls (show ↑(m+1) < y' by simpa using hy'')
    (show y < ↑(m+1) + 1 by simpa using hy') hly
  linarith

/-- Two stationary pairs with the same mixture weight coincide. -/
theorem contact_unique {q x y x' y' : ℝ} (h : Contact (m+1:ℝ) q x y)
    (h' : Contact (m+1:ℝ) q x' y') : x' = x ∧ y' = y := by
  have hxx := le_antisymm (ordered_contact h h') (ordered_contact h' h)
  subst x'
  refine ⟨rfl, mul_left_cancel₀ (sub_pos.mpr (proportion h).2).ne' ?_⟩
  exact add_left_cancel (h'.2.2.2.2.1.trans h.2.2.2.2.1.symm)

private theorem same_piece {x y : ℝ} {r : ℕ} (hx : ↑r < x ∧ x < ↑r+1)
    (hy : ↑r < y ∧ y < ↑r+1) (he : marginal x = marginal y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim ((marginal_falls hx.1 hy.2 h).ne he.symm)
  · exact h
  exact False.elim ((marginal_falls hy.1 hx.2 h).ne he)

/-- Express the mean of a two-level allocation by its lower multiplicity. -/
theorem average {a x y : ℝ} (hJ : 1 ≤ J) (h : Feasible a z)
    (he : ∀ i, z i = x ∨ z i = y) :
    let q := (Nat.card {i // z i = x} : ℝ) / J
    q * x + (1 - q) * y = a := by
  have u : (∑ i, z i) =
      ∑ i, ((if z i = x then (1:ℝ) else 0) * (x-y) + y) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : z i = x
    · simp [hi]
    simp [(he i).resolve_left hi, show y ≠ x by
      intro hxy; exact hi (((he i).resolve_left hi).trans hxy)]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h.2] at u
  dsimp only
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  field_simp
  linarith

private theorem endpoints (h : Best loss (m+1:ℝ) z) (hJ : 2 ≤ J) :
    (∃ i, z i < (m+1:ℝ)) ∧ ∃ j, (m+1:ℝ) < z j := by
  let k : Fin J := ⟨0, by omega⟩
  rcases (not_integer h hJ k m).lt_or_gt with hlt | hgt
  · exact ⟨⟨k,hlt⟩, exists_above h.1 hlt⟩
  exact ⟨exists_below h.1 hgt, ⟨k,hgt⟩⟩

/-- All maximizers use just two levels, one on each side. -/
theorem range_pair (h : Best loss (m+1:ℝ) z) (hJ : 2 ≤ J) :
    ∃ i j, z i < (m+1:ℝ) ∧ (m+1:ℝ) < z j ∧ Set.range z = {z i,z j} := by
  obtain ⟨⟨i, hi⟩, j, hj⟩ := endpoints h hJ
  have ha : 0 < (m+1:ℝ) := by positivity
  refine ⟨i,j,hi,hj,?_⟩
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k,rfl⟩
    rcases (not_integer h hJ k m).lt_or_gt with hk | hk
    · exact Or.inl (same_piece (r := m) ⟨by linarith [width h j k],hk⟩
        ⟨by linarith [width h j i],hi⟩ (stationary h hJ ha k i))
    exact Or.inr (same_piece (r := m+1)
      ⟨by simpa using hk, by rw [Nat.cast_succ]; linarith [width h k i]⟩
      ⟨by simpa using hj, by rw [Nat.cast_succ]; linarith [width h j i]⟩
      (stationary h hJ ha k j))
  rintro (rfl | rfl)
  · exact ⟨i,rfl⟩
  exact ⟨j,rfl⟩

end Poisson

open Poisson

/-- Every maximizing vector gives the unique contact pair for its multiplicity. -/
theorem Proofs.levels : TwoLevels := by
  intro J l hJ hl z hz
  obtain _ | m := l
  · omega
  rw [Nat.cast_succ] at hz ⊢
  have ha : (0:ℝ) < m + 1 := by positivity
  have h := (optimum_iff (by omega) ha).mp hz
  obtain ⟨i,j,hi,hj,he⟩ := range_pair h hJ
  refine ⟨z i,z j,he,?_⟩
  have hs : ∀ k, z k = z i ∨ z k = z j := by
    intro k
    have hk : z k ∈ Set.range z := ⟨k,rfl⟩
    rwa [he, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  have hav := average (by omega) h.1 hs
  let q := (Nat.card {k // z k = z i} : ℝ) / J
  have hc : Contact (m+1:ℝ) q (z i) (z j) :=
    ⟨by linarith [width h j i], hi, hj, by linarith [width h j i], hav,
      stationary h hJ ha i j⟩
  exact ⟨hc,fun _ _ hc' => contact_unique hc hc'⟩

end PolylogExtractors

end

/-! ## Rational enclosures for the one-bit contact equation -/

section

open Classical

namespace PolylogExtractors

namespace Poisson

open Real

/-- Exponential at the smaller endpoint of the contact bracket. -/
theorem small_left :
    0.543015779 < exp (-0.6106169) ∧ exp (-0.6106169) < 0.543015780 := by
  have he := abs_le.mp (Real.exp_bound (x := -0.6106169) (by norm_num) (n := 12) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  constructor <;> linarith

/-- Exponential at the larger endpoint. -/
theorem small_right :
    0.543015724 < exp (-0.6106170) ∧ exp (-0.6106170) < 0.543015725 := by
  have he := abs_le.mp (Real.exp_bound (x := -0.6106170) (by norm_num) (n := 12) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  constructor <;> linarith

/-- Halve an argument before applying the series, then square the bounds. -/
private theorem half_bound {x a b : ℝ} (ha : 0 < a) (h : a < exp x ∧ exp x < b) :
    a^2 < exp (2*x) ∧ exp (2*x) < b^2 := by
  rw [two_mul, exp_add, ← sq]
  constructor <;> gcongr
  · exact h.1
  exact h.2

/-- Exponential at the reflected lower endpoint. -/
theorem large_left :
    0.249229006 < exp (-1.3893831) ∧ exp (-1.3893831) < 0.249229008 := by
  have he := abs_le.mp (Real.exp_bound (x := -0.69469155) (by norm_num) (n := 12) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hu := half_bound (x := -0.69469155) (a := 0.499228411) (b := 0.499228412)
    (by norm_num) (by constructor <;> linarith)
  rw [show 2*(-0.69469155:ℝ) = -1.3893831 by norm_num] at hu
  constructor <;> linarith

/-- Exponential at the reflected upper endpoint. -/
theorem large_right :
    0.249229031 < exp (-1.3893830) ∧ exp (-1.3893830) < 0.249229033 := by
  have he := abs_le.mp (Real.exp_bound (x := -0.69469150) (by norm_num) (n := 12) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hu := half_bound (x := -0.69469150) (a := 0.499228436) (b := 0.499228437)
    (by norm_num) (by constructor <;> linarith)
  rw [show 2*(-0.69469150:ℝ) = -1.3893830 by norm_num] at hu
  constructor <;> linarith

end Poisson
end PolylogExtractors

end
