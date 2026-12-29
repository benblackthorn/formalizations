module

public import BHP9GridKernel

import Mathlib.Data.Finset.Max

public section

/- All translates are estimated, including those off the local chart. -/
noncomputable section
namespace BHP9.Packing

variable {G : Type} [Group G] {n r : ℕ}

/-- Squared-distance bounds relating group separation to the normalized trace loss. -/
structure Geometry (f : G → ℂ) (d : G → G → ℝ) (C : ℝ) : Prop where
  /-- The comparison constant is positive. -/
  pos : 0 < C
  /-- The separation function takes only nonnegative values. -/
  nonneg : ∀ x y, 0 ≤ d x y
  /-- The separation satisfies a triangle inequality with factor two. -/
  triangle : ∀ x y z, d x y ≤ 2 * (d x z + d y z)
  /-- The trace loss of the relative group element controls the separation. -/
  stripe : ∀ x y, d x y ≤ C * (1 - ‖f (x⁻¹ * y)‖)

/-- Every finite grid embeds with separation at least its step distance divided by `Dn²`. -/
@[expose] def Mesh (d : G → G → ℝ) (D : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ z : Grid n → G,
    ∀ i j, (steps i j : ℝ) ≤ D * (n : ℝ)^2 * d (z i) (z j)

/-- Geometric decay factor for one grid step in the packing estimate. -/
def ratio (C D : ℝ) : ℝ := Real.exp (-1 / (4*C*D))

/-- Product of the fifteen geometric-series bounds for the grid sum. -/
def budget (C D : ℝ) : ℝ := (2 / (1 - ratio C D))^15

theorem ratio_lt {C D : ℝ} (hc : 0 < C) (hd : 0 < D) :
    ratio C D < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))

theorem budget_pos {C D : ℝ} (hc : 0 < C) (hd : 0 < D) :
    0 < budget C D :=
  pow_pos (div_pos (by norm_num) (sub_pos.mpr (ratio_lt hc hd))) _

private theorem decay {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (k : ℕ)
    (hk : (k : ℝ) ≤ a * r * (1-x)) :
    x^r ≤ Real.exp (-1/a)^k := by
  have hw : x ≤ Real.exp (x-1) := by linarith [Real.add_one_le_exp (x-1)]
  refine (pow_le_pow_left₀ hx hw r).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Real.exp_le_exp, ← mul_div_assoc]
  apply (le_div_iff₀ ha).mpr
  nlinarith only [hk]

theorem translates {C D : ℝ} {f : G → ℂ} {d : G → G → ℝ}
    (h : Geometry f d C) (hd : 0 < D) (hn : 0 < n) (hr : n^2 ≤ r)
    (z : Grid n → G)
    (hz : ∀ i j, (steps i j : ℝ) ≤ D * (n : ℝ)^2 * d (z i) (z j)) (g : G) :
    (∑ i : Grid n, ‖f ((z i)⁻¹ * g)‖^r) ≤ budget C D := by
  have ne : (Finset.univ : Finset (Grid n)).Nonempty :=
    ⟨fun _ => ⟨0,hn⟩, Finset.mem_univ _⟩
  obtain ⟨j,_,best⟩ := Finset.exists_max_image Finset.univ
    (fun i => -d (z i) g) ne
  have hc := h.pos
  refine le_trans ?_ (lanes (ρ := ratio C D) (Real.exp_pos _).le (ratio_lt hc hd) j)
  refine Finset.sum_le_sum (fun i _ => ?_)
  have near : d (z j) g ≤ d (z i) g :=
    neg_le_neg_iff.mp (best i (Finset.mem_univ i))
  have hr' : (n : ℝ)^2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hfour : d (z i) (z j) ≤ 4 * d (z i) g := by
    linarith only [h.triangle (z i) (z j) g,near]
  apply decay (norm_nonneg _) (show 0 < 4*C*D by positivity) (steps i j)
  calc
    _ ≤ D * (n : ℝ)^2 * d (z i) (z j) := hz i j
    _ ≤ D * (r : ℝ) * d (z i) (z j) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' hd.le) (h.nonneg _ _)
    _ ≤ D * (r : ℝ) * (4 * d (z i) g) :=
      mul_le_mul_of_nonneg_left hfour (by positivity)
    _ ≤ D * (r : ℝ) * (4 * (C * (1 - ‖f ((z i)⁻¹ * g)‖))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (h.stripe (z i) g) (by norm_num)) (by positivity)
    _ = _ := by ring

end BHP9.Packing
end
