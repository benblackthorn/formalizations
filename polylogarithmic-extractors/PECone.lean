module

public import PEConeFinishTranslation
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Logic.Equiv.Fin.Basic

public section
noncomputable section

/-! # Squared translation and shear costs at all order parameters -/

section

namespace PolylogExtractors.Stagger.Walk
open Finset Grid
variable {a Q : ℕ} [NeZero a] [NeZero Q]

theorem lifted_translation (f : Cube a → ℝ) (j : Fin 3)
    (h : changeSq f (cubeShift a j) ≤ 8 / 10000 * energy f) :
    (∑ x, shiftCost (lift Q f) j x) ≤ 8 / 10000 * mass (lift Q f) univ := by
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [mass, Fintype.sum_prod_type, mul_sum]
  apply sum_le_sum
  intro t _
  simp only [shiftCost, lift, coeff_shift, coeff_mass]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem lifted_shear (f : Cube a → ℝ) (axis pos : Bool)
    (h : ∀ m, changeSq f (movePerm a m) ≤ 8 / 10000 * energy f) :
    (∑ x, ‖lift Q f x - lift Q f (shearTau a Q axis pos x)‖ ^ 2) ≤
      8 / 10000 * mass (lift Q f) univ := by
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [mass, Fintype.sum_prod_type, mul_sum]
  apply sum_le_sum
  intro t _
  simp only [shearTau, Equiv.prodShear_apply, lift, coeff_shear, coeff_mass]
  have u := h (.inr (axis,pos,shearDigit (shearB axis pos t)))
  rw [movePerm, signed_shearDigit (abs_shearB_le (NeZero.pos Q) axis pos t)] at u
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)

end PolylogExtractors.Stagger.Walk

end

/-! ## Numerical estimates for the four-cone comparison -/

section

namespace PolylogExtractors.Stagger.Walk

theorem order_fraction {a Q : ℕ} [NeZero a] [NeZero Q] (hq : 10000 * a ^ 6 < Q) :
    (1:ℝ) ≤ 1 / 10000 * (Q:ℝ)^2 := by
  have hp := Nat.pow_le_pow_right (NeZero.pos Q) (by decide : 1 ≤ 2)
  rw [pow_one] at hp
  have : 0 < a ^ 6 := pow_pos (NeZero.pos a) 6
  have hq' : 10000 ≤ Q ^ 2 := by omega
  have : (10000:ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast hq'
  linarith only [this]

theorem covered_mass {M R S T : ℝ} (h : M ≤ R + S + 16*T)
    (hT : T ≤ 3 * (8/10000 * M)) (hS : S ≤ 1 / 10000 * M) :
    (1 - 385 / 10000) * M ≤ R := by
  linarith only [h, hT, hS]

theorem large_prime (a : ℕ) : ∃ Q : ℕ, 10000*a^6 < Q ∧ Q.Prime :=
  Nat.exists_infinite_primes (10000*a^6+1)

end PolylogExtractors.Stagger.Walk

end

section

namespace PolylogExtractors.Stagger.Walk
open Finset Grid

variable {a Q : ℕ} [NeZero a] [NeZero Q]

theorem lift_zero_order (hq : 10000 * a ^ 6 < Q) (f : Cube a → ℝ) :
    (∑ x : ConePoint a Q, if x.1 = 0 then ‖lift Q f x‖ ^ 2 else 0) ≤
      1 / 10000 * mass (lift Q f) univ := by
  rw [Fintype.sum_prod_type, sum_eq_single_of_mem (0 : ZMod Q × ZMod Q) (mem_univ _)]
  · rw [lift_mass]
    simp only [ite_true, lift, coeff_mass]
    rw [← mul_assoc]
    exact le_mul_of_one_le_left
      (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)) (order_fraction hq)
  · intro t _ ht
    simp [ht]

end PolylogExtractors.Stagger.Walk

end

/-! ## Bounding the mass of good pairs from below under small moves -/

section

namespace PolylogExtractors.Stagger.Walk
open Finset Grid

variable {a Q : ℕ} [NeZero a] [NeZero Q]

private theorem cover {f : Cube a → ℝ} (hf : ∑ x, f x = 0) (x : ConePoint a Q) :
    ‖lift Q f x‖ ^ 2 ≤
      (if x ∈ goodPairs a Q then ‖lift Q f x‖ ^ 2 else 0) +
      (if x.1 = 0 then ‖lift Q f x‖ ^ 2 else 0) +
      16 * ∑ j, shiftCost (lift Q f) j x := by
  have hc : 0 ≤ 16 * ∑ j, shiftCost (lift Q f) j x :=
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
  by_cases hg : x ∈ goodPairs a Q
  · rw [ite_eq_left hg]
    apply le_add_of_le_of_nonneg _ hc
    apply le_add_of_nonneg_right
    split
    · exact sq_nonneg _
    · exact le_rfl
  rw [ite_eq_right hg, zero_add]
  by_cases ht : x.1 = 0
  · rw [ite_eq_left ht]
    exact le_add_of_nonneg_right hc
  rw [ite_eq_right ht, zero_add]
  by_cases hv : x.2 = 0
  · rw [lift, hv, coeff_zero hf, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact hc
  exact shift_loss (lift Q f) x ht hv hg

theorem lower {f : Cube a → ℝ} (hf : ∑ x, f x = 0)
    (hQa : 10000 * a ^ 6 < Q)
    (h : ∀ m, changeSq f (movePerm a m) ≤ 8 / 10000 * energy f) :
    (1 - 385 / 10000) * mass (lift Q f) univ ≤ mass (lift Q f) (goodPairs a Q) := by
  have hcov := sum_le_sum (s := univ) (fun x _ => cover (Q := Q) hf x)
  rw [sum_add_distrib, sum_add_distrib, sum_ite_mem_eq, ← mul_sum, sum_comm] at hcov
  change mass (lift Q f) univ ≤ mass (lift Q f) (goodPairs a Q) + _ + _ at hcov
  have hthree := sum_le_sum (s := univ)
    (fun j _ => lifted_translation (Q := Q) f j (h (.inl j)))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hthree
  exact covered_mass hcov hthree (lift_zero_order hQa f)

end PolylogExtractors.Stagger.Walk

end

/-! ## Reduction of the two integer coordinate equations modulo the prime -/

section

namespace PolylogExtractors.Grid

variable {Q : ℕ} [NeZero Q]

private theorem zero_mod_of_eq (t : ZMod Q) (u z : ℤ)
    (h : (Q : ℤ) * u - t.val * z = 0) : t * (z : ZMod Q) = 0 := by
  have e := congrArg (fun r : ℤ => (r : ZMod Q)) (sub_eq_zero.mp h)
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    ZMod.natCast_zmod_val] at e
  exact e.symm

/-- When the order parameter is nonzero, two vanishing coordinates force the
    entire frequency to vanish if the third coordinate is small enough. -/
theorem cone_equations_zero (hQ : Q.Prime) {t : ZMod Q × ZMod Q} (ht : t ≠ 0)
    {u v z : ℤ} (hz : |z| < (Q : ℤ)) (hu : (Q : ℤ) * u - t.1.val * z = 0)
    (hv : (Q : ℤ) * v - t.2.val * z = 0) : u = 0 ∧ v = 0 ∧ z = 0 := by
  let : Fact Q.Prime := ⟨hQ⟩
  have hzQ : (z : ZMod Q) = 0 := by
    by_contra hn
    exact ht (Prod.ext ((mul_eq_zero.mp (zero_mod_of_eq t.1 u z hu)).resolve_right hn)
      ((mul_eq_zero.mp (zero_mod_of_eq t.2 v z hv)).resolve_right hn))
  have he := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd z Q).mp hzQ) hz
  rw [he, mul_zero, sub_zero] at hu hv
  have hq : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ.ne_zero
  exact ⟨(mul_eq_zero.mp hu).resolve_left hq, (mul_eq_zero.mp hv).resolve_left hq, he⟩

end PolylogExtractors.Grid

end

/-! ## The integer vector of a good pair is nonzero -/

section

namespace PolylogExtractors.Grid

variable {a Q : ℕ}

private theorem zero_of_centered (x : ZMod a) (hx : centered x = 0) : x = 0 := by
  rw [← centered_cast x, hx, Int.cast_zero]

/-- A good pair has a nonzero parameter and bounded frequency representatives. -/
theorem coneY_ne_zero [NeZero a] [NeZero Q] (hQ : Q.Prime) (haQ : a < Q)
    {x : ConePoint a Q} (hx : x ∈ goodPairs a Q) : coneY x ≠ 0 := by
  obtain ⟨ht, hv, _⟩ := (mem_goodPairs x).mp hx
  intro h
  have hz : |centered x.2.2.2| < (Q : ℤ) := by
    have := centered_abs_le x.2.2.2
    omega
  obtain ⟨h₁, h₂, h₃⟩ := cone_equations_zero hQ ht
    (u := centered x.2.1) (v := centered x.2.2.1) hz (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact hv (Prod.ext (zero_of_centered _ h₁)
    (Prod.ext (zero_of_centered _ h₂) (zero_of_centered _ h₃)))

end PolylogExtractors.Grid

end

/-! ## The shear in integer coordinates -/

section

namespace PolylogExtractors.Grid

variable {a Q : ℕ}

private theorem row_small {u v z h b : ℤ} (hu : 16 * |u| < (a : ℤ))
    (hv : 16 * |v| < (a : ℤ)) (hz : 16 * |z| < (a : ℤ))
    (hh : |h| ≤ 3) (hb : |b| ≤ 3) :
    2 * |u + h * v + b * z| < (a : ℤ) := by
  have h₁ : |h * v| ≤ 3 * |v| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  have h₂ : |b * z| ≤ 3 * |z| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have h₃ := abs_add_le u (h * v)
  have h₄ := abs_add_le (u + h * v) (b * z)
  omega

private theorem centered_step [NeZero a] {u v z : ZMod a}
    (hu : 16 * |centered u| < (a : ℤ)) (hv : 16 * |centered v| < (a : ℤ))
    (hz : 16 * |centered z| < (a : ℤ)) (pos : Bool) {b : ℤ} (hb : |b| ≤ 3) :
    centered (u + (shearH pos : ZMod a) * v + (b : ZMod a) * z) =
      centered u + shearH pos * centered v + b * centered z := by
  have hh : |shearH pos| ≤ 3 := by cases pos <;> norm_num [shearH]
  simpa only [Int.cast_add, Int.cast_mul, centered_cast] using
    centered_of_small _ (row_small hu hv hz hh hb)

/-- Shear one integer coordinate by three times the other, with the chosen sign. -/
@[expose] def shearY (axis pos : Bool) (y : ℤ × ℤ) : ℤ × ℤ :=
  if axis then (y.1 + shearH pos * y.2, y.2) else (y.1, y.2 + shearH pos * y.1)

/-- On a good pair, the row does not wrap. The two carry terms then cancel. -/
theorem coneY_shear [NeZero a] [NeZero Q] (axis pos : Bool)
    {x : ConePoint a Q} (hx : x ∈ goodPairs a Q) :
    coneY (shearTau a Q axis pos x) = shearY axis pos (coneY x) := by
  obtain ⟨_, _, hu, hv, hz⟩ := (mem_goodPairs x).mp hx
  have hQ := NeZero.pos Q
  cases axis
  · refine Prod.ext rfl ?_
    change (Q : ℤ) * centered (x.2.2.1 + (shearH pos : ZMod a) * x.2.1 +
        (shearB false pos x.1 : ZMod a) * x.2.2.2)
      - ((planeShear Q false pos x.1).2.val : ℤ) * centered x.2.2.2 =
      (coneY x).2 + shearH pos * (coneY x).1
    rw [centered_step hv hu hz pos (abs_shearB_le hQ false pos x.1),
      planeShear_val_false hQ pos x.1]
    simp only [coneY]
    ring
  · refine Prod.ext ?_ rfl
    change (Q : ℤ) * centered (x.2.1 + (shearH pos : ZMod a) * x.2.2.1 +
        (shearB true pos x.1 : ZMod a) * x.2.2.2)
      - ((planeShear Q true pos x.1).1.val : ℤ) * centered x.2.2.2 =
      (coneY x).1 + shearH pos * (coneY x).2
    rw [centered_step hu hv hz pos (abs_shearB_le hQ true pos x.1),
      planeShear_val_true hQ pos x.1]
    simp only [coneY]
    ring

end PolylogExtractors.Grid

end

/-! ## The four image sectors of the integer plane -/

section

namespace PolylogExtractors.Grid

/-- Choose the first coordinate for a shear exactly on the vertical cone. -/
@[expose] def coneAxis (y : ℤ × ℤ) : Bool := decide (|y.1| < |y.2|)

/-- Test whether the first coordinate has larger absolute value and whether the two
strict positivity tests agree. -/
@[expose] def coneTag (y : ℤ × ℤ) : Bool × Bool :=
  (decide (|y.2| < |y.1|), decide (0 < y.1 ↔ 0 < y.2))

private theorem dominates (pos : Bool) {u v : ℤ} (h : |u| ≤ |v|) (hv : v ≠ 0) :
    |v| < |u + shearH pos * v| ∧ ((0 < u + shearH pos * v ↔ 0 < v) ↔ pos = true) := by
  cases pos <;> simp [shearH, abs_eq_max_neg] at h ⊢ <;> omega

/-- A nonzero input in the chosen cone determines the shear from its output. -/
theorem coneTag_shear (axis pos : Bool) {y : ℤ × ℤ}
    (hy : y ≠ 0) (ha : coneAxis y = axis) : coneTag (shearY axis pos y) = (axis, pos) := by
  cases axis
  · rw [coneAxis, decide_eq_false_iff_not] at ha
    have hn : y.1 ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at ha
      exact hy (Prod.ext hz (abs_eq_zero.mp (le_antisymm (le_of_not_gt ha) (abs_nonneg _))))
    obtain ⟨hdom, hsign⟩ := dominates pos (le_of_not_gt ha) hn
    refine Prod.ext ?_ ?_
    · change decide (|y.2 + shearH pos * y.1| < |y.1|) = false
      exact decide_eq_false_iff_not.mpr hdom.not_gt
    · change decide (0 < y.1 ↔ 0 < y.2 + shearH pos * y.1) = pos
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact Iff.comm.trans hsign
  · rw [coneAxis, decide_eq_true_eq] at ha
    have hn : y.2 ≠ 0 := abs_pos.mp ((abs_nonneg _).trans_lt ha)
    obtain ⟨hdom, hsign⟩ := dominates pos ha.le hn
    refine Prod.ext ?_ ?_
    · change decide (|y.2| < |y.1 + shearH pos * y.2|) = true
      exact decide_eq_true_iff.mpr hdom
    · change decide (0 < y.1 + shearH pos * y.2 ↔ 0 < y.2) = pos
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact hsign

end PolylogExtractors.Grid

end

/-! ## Pairwise disjoint images of the four cone slices -/

section

namespace PolylogExtractors.Grid

/-- Each shear takes inputs whose other coordinate is at least as large in modulus.
    Ties go to the shears that change the second coordinate. -/
@[expose] def coneSlice (a Q : ℕ) [NeZero a] [NeZero Q] (axis : Bool) :
    Finset (ConePoint a Q) :=
  (goodPairs a Q).filter fun x => coneAxis (coneY x) = axis

variable {a Q : ℕ} [NeZero a] [NeZero Q]

private theorem tag_of_image (hQ : Q.Prime) (haQ : a < Q) (axis pos : Bool)
    {w : ConePoint a Q}
    (hw : w ∈ (coneSlice a Q axis).image (shearTau a Q axis pos)) :
    coneTag (coneY w) = (axis, pos) := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hg, hs⟩ := Finset.mem_filter.mp hx
  rw [coneY_shear axis pos hg]
  exact coneTag_shear axis pos (coneY_ne_zero hQ haQ hg) hs

/-- The changed axis and sign can be recovered from each point in an image. -/
theorem disjoint_cone_images (hQ : Q.Prime) (haQ : a < Q) :
    Pairwise (fun i j : Bool × Bool =>
      Disjoint ((coneSlice a Q i.1).image (shearTau a Q i.1 i.2))
        ((coneSlice a Q j.1).image (shearTau a Q j.1 j.2))) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro w hi hj
  exact hij ((tag_of_image hQ haQ i.1 i.2 hi).symm.trans (tag_of_image hQ haQ j.1 j.2 hj))

/-- Each good pair contributes to the input sets for both signs of its chosen axis. -/
theorem sum_cone_mass (f : ConePoint a Q → ℂ) :
    ∑ i : Bool × Bool, mass f (coneSlice a Q i.1) = 2 * mass f (goodPairs a Q) := by
  have hs : mass f (coneSlice a Q true) + mass f (coneSlice a Q false) =
      mass f (goodPairs a Q) := by
    unfold mass coneSlice
    simpa only [Bool.not_eq_true] using Finset.sum_filter_add_sum_filter_not
      (goodPairs a Q) (fun x => coneAxis (coneY x) = true) (fun x => ‖f x‖ ^ 2)
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [← hs]
  ring

end PolylogExtractors.Grid

end

/-! ## An upper bound on the mass of good pairs -/

section

namespace PolylogExtractors.Grid

/-- If each shear almost preserves the function, good pairs carry less than
    96.15 percent of the total mass. -/
theorem good_mass_lt {a Q : ℕ} [NeZero a] [NeZero Q]
    (ha : 2 ≤ a) (hQ : Q.Prime) (hQa : 10000 * a ^ 6 < Q)
    (f : ConePoint a Q → ℂ) (hM : 0 < mass f Finset.univ)
    (hT : ∀ axis pos : Bool, (∑ x, ‖f x - f (shearTau a Q axis pos x)‖ ^ 2) ≤
      8 / 10000 * mass f Finset.univ) :
    mass f (goodPairs a Q) < (1 - 385 / 10000) * mass f Finset.univ := by
  have hpow : a ^ 1 ≤ a ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [pow_one] at hpow
  have haQ : a < Q := by omega
  let e : Fin 4 ≃ Bool × Bool :=
    (finProdFinEquiv (m := 2) (n := 2)).symm.trans (Equiv.prodCongr finTwoEquiv finTwoEquiv)
  refine lt_of_not_ge fun hn => ?_
  refine not_pairwise_disjoint_images f (fun i => shearTau a Q (e i).1 (e i).2)
    (fun i => coneSlice a Q (e i).1) hM (fun i => hT (e i).1 (e i).2) ?_ ?_
  · rw [Equiv.sum_comp e (fun j => mass f (coneSlice a Q j.1)), sum_cone_mass, mul_assoc]
    exact mul_le_mul_of_nonneg_left hn (by norm_num)
  · intro i j hij
    exact disjoint_cone_images hQ haQ (fun h => hij (e.injective h))

end PolylogExtractors.Grid

end
