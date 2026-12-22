module

public import Mathlib.Data.ZMod.ValMinAbs
public import PEStaggerMoveBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

public section
noncomputable section

/-! # Orthogonality of the cube characters -/

section

open scoped ComplexConjugate

namespace PolylogExtractors.Grid

variable {a : ℕ} [NeZero a]

private theorem sum_character_mul (t : ZMod a) :
    ∑ j : ZMod a, ZMod.stdAddChar (t * j) =
      if t = 0 then (Fintype.card (ZMod a) : ℂ) else 0 := by
  simp_rw [mul_comm t]
  rw [AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar a)]
  split <;> simp

private theorem sum_character_dot (x : Cube a) :
    ∑ v : Cube a, character (dot x v) =
      if x = 0 then (Fintype.card (Cube a) : ℂ) else 0 := by
  obtain ⟨x, y, z⟩ := x
  simp only [Cube, Fintype.sum_prod_type, character, dot, AddChar.map_add_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, sum_character_mul]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;>
    simp [hx, hy, hz, Prod.ext_iff, Fintype.card_prod, mul_assoc]

private theorem character_pair (x y : ZMod a) :
    character x * conj (character y) = character (x - y) := by
  have hy : ‖character y‖ = 1 := Circle.norm_coe (ZMod.toCircle y)
  rw [← Complex.inv_eq_conj hy, ← div_eq_mul_inv]
  exact (ZMod.stdAddChar.map_sub_eq_div x y).symm

/-- Distinct positions give orthogonal functions of frequency. -/
theorem cube_orthogonality (x y : Cube a) :
    ∑ v : Cube a, character (dot x v) * conj (character (dot y v)) =
      if x = y then (Fintype.card (Cube a) : ℂ) else 0 := by
  have h (v : Cube a) : dot x v - dot y v = dot (x - y) v := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub, sub_mul]
    abel
  simp only [character_pair, h, sum_character_dot, sub_eq_zero]

end PolylogExtractors.Grid

end

/-! ## Parseval's identity for the cube -/

section

open scoped ComplexConjugate

namespace PolylogExtractors.Grid

variable {a : ℕ} [NeZero a]

private theorem expand_square (f : Cube a → ℂ) (v : Cube a) :
    (∑ x, f x * character (dot x v)) * conj (∑ x, f x * character (dot x v)) =
      ∑ x, ∑ y, (f x * conj (f y)) *
        (character (dot x v) * conj (character (dot y v))) := by
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, mul_mul_mul_comm]

/-- Orthogonality gives Parseval's identity for the unnormalized transform. -/
theorem cube_parseval (f : Cube a → ℂ) :
    (∑ v : Cube a, ‖∑ x, f x * character (dot x v)‖ ^ 2) =
      (Fintype.card (Cube a) : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum,
    Complex.sq_norm, ← Complex.mul_conj, expand_square]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, cube_orthogonality, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact mul_comm _ _

end PolylogExtractors.Grid

end

/-! ## Fourier coefficients of real functions on the cube -/

section

namespace PolylogExtractors.Stagger.Walk
open Finset Grid

variable {a : ℕ} [NeZero a]

/-- Unnormalized Fourier sum at `v` using the character of `dot x v`. -/
@[expose] def coeff (f : Cube a → ℝ) (v : Cube a) : ℂ :=
  ∑ x, (f x : ℂ) * character (dot x v)

theorem coeff_zero {f : Cube a → ℝ} (hf : ∑ x, f x = 0) : coeff f 0 = 0 := by
  simp [coeff, character, dot, ← Complex.ofReal_sum, hf]

theorem coeff_mass (f : Cube a → ℝ) :
    ∑ v, ‖coeff f v‖ ^ 2 = (Fintype.card (Cube a) : ℝ) * energy f := by
  simpa only [energy, coeff, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    cube_parseval (a := a) (fun x => (f x : ℂ))

end PolylogExtractors.Stagger.Walk

end

/-! ## Parseval for one permutation difference -/

section

namespace PolylogExtractors.Stagger.Walk
open Finset Grid
variable {a : ℕ} [NeZero a]

/-- Parseval after a permutation of the original values. -/
theorem coeff_change (f : Cube a → ℝ) (e : Equiv.Perm (Cube a)) :
    ∑ v, ‖coeff f v - ∑ x, (f x : ℂ) * character (dot (e x) v)‖ ^ 2 =
      (Fintype.card (Cube a) : ℝ) * changeSq f e := by
  have h (v : Cube a) : coeff (fun x => f x - f (e.symm x)) v =
      coeff f v - ∑ x, (f x : ℂ) * character (dot (e x) v) := by
    simp only [coeff, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
    rw [← Equiv.sum_comp e (fun x => (f (e.symm x) : ℂ) * character (dot x v))]
    simp only [Equiv.symm_apply_apply]
  have q := coeff_mass (fun x => f x - f (e.symm x))
  simp_rw [h] at q
  rw [q, energy, changeSq, ← Equiv.sum_comp e (fun x => (f x - f (e.symm x)) ^ 2)]
  simp only [Equiv.symm_apply_apply]
  congr 1
  exact sum_congr rfl fun x _ => by ring

end PolylogExtractors.Stagger.Walk

end

/-! ## Fourier transforms of translation and shear differences -/

section

namespace PolylogExtractors.Stagger.Walk
open Finset Grid
variable {a : ℕ} [NeZero a]

theorem coeff_shift (f : Cube a → ℝ) (j : Fin 3) :
    ∑ v, ‖coeff f v - character (dot (unitStep a j) v) * coeff f v‖ ^ 2 =
      (Fintype.card (Cube a) : ℝ) * changeSq f (cubeShift a j) := by
  rw [← coeff_change]
  refine sum_congr rfl fun v _ => ?_
  have h (x : Cube a) :
      dot (cubeShift a j x) v = dot (unitStep a j) v + dot x v := cubeShift_dot a j x v
  have e : character (dot (unitStep a j) v) * coeff f v =
      ∑ x, (f x : ℂ) * character (dot (cubeShift a j x) v) := by
    rw [coeff, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [h]
    simp only [character, ZMod.stdAddChar.map_add_eq_mul, mul_left_comm]
  rw [e]

theorem coeff_shear (f : Cube a → ℝ) (axis pos : Bool) (b : ℤ) :
    ∑ v, ‖coeff f v - coeff f (dualShear a axis pos b v)‖ ^ 2 =
      (Fintype.card (Cube a) : ℝ) * changeSq f (cubeShear a axis pos b) := by
  have h (x v : Cube a) : dot (cubeShear a axis pos b x) v =
      dot x (dualShear a axis pos b v) := cubeShear_dot a axis pos b x v
  rw [← coeff_change]
  simp only [h, coeff]

end PolylogExtractors.Stagger.Walk

end

/-! ## Small frequencies and integer coordinates for the cone argument -/

section

namespace PolylogExtractors.Grid

/-- An order parameter paired with a frequency on the cube. -/
abbrev ConePoint (a Q : ℕ) := (ZMod Q × ZMod Q) × Cube a

variable {a Q : ℕ}

/-- Take the negative representative at a half-turn. -/
@[expose] def centered (x : ZMod a) : ℤ := -(-x).valMinAbs

@[simp] theorem centered_cast (x : ZMod a) : (centered x : ZMod a) = x := by
  simp [centered]

theorem centered_abs_le [NeZero a] (x : ZMod a) : 2 * |centered x| ≤ (a : ℤ) := by
  have ⟨hl, hu⟩ := (-x).valMinAbs_mem_Ioc
  rw [centered, abs_neg, abs_eq_max_neg]
  omega

/-- No reduction is needed strictly inside a half-turn. -/
theorem centered_of_small [NeZero a] (k : ℤ) (h : 2 * |k| < (a : ℤ)) :
    centered (k : ZMod a) = k := by
  have hk : (-(k : ZMod a)).valMinAbs = -k := by
    apply (ZMod.valMinAbs_spec _ _).2
    rw [abs_eq_max_neg] at h
    exact ⟨by simp, by omega, by omega⟩
  rw [centered, hk, neg_neg]

/-- The integer coordinates after removing the motion of the order parameter. -/
@[expose] def coneY (x : ConePoint a Q) : ℤ × ℤ :=
  ((Q : ℤ) * centered x.2.1 - x.1.1.val * centered x.2.2.2,
   (Q : ℤ) * centered x.2.2.1 - x.1.2.val * centered x.2.2.2)

/-- Keep nonzero parameters and frequencies below a sixteenth of a turn in every coordinate. -/
@[expose] def goodPairs (a Q : ℕ) [NeZero a] [NeZero Q] : Finset (ConePoint a Q) :=
  Finset.univ.filter fun x => x.1 ≠ 0 ∧ x.2 ≠ 0 ∧
    16 * |centered x.2.1| < (a : ℤ) ∧ 16 * |centered x.2.2.1| < (a : ℤ) ∧
    16 * |centered x.2.2.2| < (a : ℤ)

theorem mem_goodPairs [NeZero a] [NeZero Q] (x : ConePoint a Q) :
    x ∈ goodPairs a Q ↔ x.1 ≠ 0 ∧ x.2 ≠ 0 ∧
      16 * |centered x.2.1| < (a : ℤ) ∧ 16 * |centered x.2.2.1| < (a : ℤ) ∧
      16 * |centered x.2.2.2| < (a : ℤ) := by
  simp only [goodPairs, Finset.mem_filter, Finset.mem_univ, true_and]

end PolylogExtractors.Grid

end

/-! ## Four permutations of an almost invariant function -/

section

namespace PolylogExtractors.Grid

variable {Ω : Type*}

/-- The squared norm of a function restricted to a finite set. -/
@[expose] def mass (f : Ω → ℂ) (A : Finset Ω) : ℝ := ∑ x ∈ A, ‖f x‖ ^ 2

private theorem norm_sq_transport (z w : ℂ) :
    ‖z‖ ^ 2 ≤ 5 / 4 * ‖w‖ ^ 2 + 5 * ‖z - w‖ ^ 2 := by
  have ht := pow_le_pow_left₀ (norm_nonneg z) (norm_le_norm_add_norm_sub' z w) 2
  nlinarith only [ht, sq_nonneg (‖w‖ - 4 * ‖z - w‖)]

variable [Fintype Ω] [DecidableEq Ω]

private theorem mass_transport (f : Ω → ℂ) (e : Equiv.Perm Ω) (A : Finset Ω) :
    mass f A ≤ 5 / 4 * mass f (A.image e) + 5 * ∑ x, ‖f x - f (e x)‖ ^ 2 := by
  calc
    mass f A ≤ ∑ x ∈ A, (5 / 4 * ‖f (e x)‖ ^ 2 + 5 * ‖f x - f (e x)‖ ^ 2) :=
      Finset.sum_le_sum fun x _ => norm_sq_transport (f x) (f (e x))
    _ = 5 / 4 * mass f (A.image e) + 5 * ∑ x ∈ A, ‖f x - f (e x)‖ ^ 2 := by
      rw [mass, Finset.sum_image e.injective.injOn, Finset.sum_add_distrib,
        Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (by norm_num))

/-- Four nearly invariant permutations cannot send these sets to disjoint images. -/
theorem not_pairwise_disjoint_images (f : Ω → ℂ) (T : Fin 4 → Equiv.Perm Ω)
    (B : Fin 4 → Finset Ω) (hM : 0 < mass f Finset.univ)
    (hT : ∀ i, (∑ x, ‖f x - f (T i x)‖ ^ 2) ≤ 8 / 10000 * mass f Finset.univ)
    (hB : (∑ i, mass f (B i)) ≥ 2 * (1 - 385 / 10000) * mass f Finset.univ) :
    ¬ Pairwise (fun i j => Disjoint ((B i).image (T i)) ((B j).image (T j))) := by
  intro hd
  have him : (∑ i, mass f ((B i).image (T i))) ≤ mass f Finset.univ := by
    have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4)))
        (fun i => (B i).image (T i)) := fun _ _ _ _ hij => hd hij
    unfold mass
    rw [← Finset.sum_biUnion hpair]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hi (i : Fin 4) : mass f (B i) ≤
      5 / 4 * mass f ((B i).image (T i)) + 5 * (8 / 10000 * mass f Finset.univ) :=
    (mass_transport f (T i) (B i)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hT i) (by norm_num)))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  linarith only [hM, hB, him, hsum]

end PolylogExtractors.Grid

end

/-! ## Lifting real functions to the order and frequency pairs -/

section

namespace PolylogExtractors.Stagger.Walk
open Finset Grid

variable {a Q : ℕ} [NeZero a] [NeZero Q]

/-- Fourier coefficient at the cube coordinate, constant along the two extra coordinates. -/
@[expose] def lift (Q : ℕ) (f : Cube a → ℝ) (x : ConePoint a Q) : ℂ :=
  coeff f x.2

theorem lift_mass (f : Cube a → ℝ) :
    mass (lift Q f) univ = (Q:ℝ)^2 * ((Fintype.card (Cube a) : ℝ) * energy f) := by
  rw [mass, Fintype.sum_prod_type]
  simp only [lift, coeff_mass, sum_const, card_univ, Fintype.card_prod, ZMod.card,
    nsmul_eq_mul, Nat.cast_mul, sq (Q:ℝ)]

end PolylogExtractors.Stagger.Walk

end

/-! ## Chord lengths for the standard character -/

section

open scoped Real

namespace PolylogExtractors.Grid

private theorem chord_real {t : ℝ} (h : |t| ≤ 1 / 2) :
    4 * |t| ≤ ‖Complex.exp (Complex.I * ((2 * (π * t) : ℝ) : ℂ)) - 1‖ := by
  have harg : |π * t| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h Real.pi_pos.le
  have hsin := Real.mul_abs_le_abs_sin harg
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hsin
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ two_ne_zero,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [hsin]

/-- A representative at least one sixteenth of a turn from zero has chord at least a quarter. -/
theorem chord_bound {a : ℕ} [NeZero a] {x : ZMod a} {k : ℤ} (hx : (k : ZMod a) = x)
    (hlo : (a : ℤ) ≤ 16 * |k|) (hhi : 2 * |k| ≤ (a : ℤ)) :
    1 / 4 ≤ ‖1 - character x‖ := by
  have ha : 0 < (a : ℝ) := by exact_mod_cast NeZero.pos a
  have hl : (a : ℝ) ≤ 16 * |(k : ℝ)| := by exact_mod_cast hlo
  have hh : 2 * |(k : ℝ)| ≤ (a : ℝ) := by exact_mod_cast hhi
  have hangle : 2 * (π : ℂ) * Complex.I * k / a =
      Complex.I * ((2 * (π * ((k : ℝ) / a)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [← hx, character, ZMod.stdAddChar_coe, norm_sub_rev, hangle]
  refine le_trans ?_ (chord_real ?_)
  · rw [abs_div, abs_of_pos ha, ← mul_div_assoc, le_div_iff₀ ha]
    linarith only [hl]
  · rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    linarith only [hh]

end PolylogExtractors.Grid

end

/-! ## Translation errors control the large frequencies -/

section

namespace PolylogExtractors.Grid

variable {a Q : ℕ} [NeZero a]

/-- Squared change at one frequency under a unit translation. -/
@[expose] def shiftCost (f : ConePoint a Q → ℂ) (j : Fin 3) (x : ConePoint a Q) : ℝ :=
  ‖f x - character (dot (unitStep a j) x.2) * f x‖ ^ 2

private theorem chord_loss {u : ZMod a} (hu : (a : ℤ) ≤ 16 * |centered u|) (z : ℂ) :
    ‖z‖ ^ 2 ≤ 16 * ‖z - character u * z‖ ^ 2 := by
  have h := chord_bound (centered_cast u) hu (centered_abs_le u)
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) h 2
  rw [show z - character u * z = (1 - character u) * z by rw [sub_mul, one_mul],
    norm_mul, mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg ‖z‖)]

variable [NeZero Q]

private theorem large_coordinate (x : ConePoint a Q) (ht : x.1 ≠ 0) (hv : x.2 ≠ 0)
    (hg : x ∉ goodPairs a Q) :
    ∃ j : Fin 3, (a : ℤ) ≤ 16 * |centered (dot (unitStep a j) x.2)| := by
  by_contra! h
  exact hg ((mem_goodPairs x).mpr ⟨ht, hv,
    by simpa [dot, unitStep] using h 0,
    by simpa [dot, unitStep] using h 1,
    by simpa [dot, unitStep] using h 2⟩)

/-- A single large coordinate gives a charge to one of the three translations. -/
theorem shift_loss (f : ConePoint a Q → ℂ) (x : ConePoint a Q) (ht : x.1 ≠ 0) (hv : x.2 ≠ 0)
    (hg : x ∉ goodPairs a Q) : ‖f x‖ ^ 2 ≤ 16 * ∑ j, shiftCost f j x := by
  obtain ⟨j, hj⟩ := large_coordinate x ht hv hg
  have he : shiftCost f j x ≤ ∑ k, shiftCost f k x :=
    Finset.single_le_sum (f := fun k => shiftCost f k x) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  exact (chord_loss hj (f x)).trans (mul_le_mul_of_nonneg_left he (by norm_num))

end PolylogExtractors.Grid

end
