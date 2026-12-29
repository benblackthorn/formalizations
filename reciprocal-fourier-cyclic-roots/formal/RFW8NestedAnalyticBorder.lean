module

public import Cyc22BandEightOneRepeatNestedIntegerReadback
public import RFCentralPrimeParseval

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section
namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open ZeroRepeat (inverseEvaluationRoot inverseEvaluationRoot_primitive)
open RF.CyclicRootRoles.At22.OneRepeatCircular
  (Terms evalTerms detTerms eval_append det_zero_iff constantBuckets)
open RF.Central11.CoefficientSaturation (character character_add)

/-- Character value minus its value at the negative argument. -/
@[expose] def w8NestedSine (w : ℂ) (x : K) : ℂ :=
  character w 1 x - character w 1 (-x)

private theorem eval_single_as_character (w : ℂ) (n : ℕ) (c : ℤ) :
    evalTerms w [(n,c)] = (c : ℂ) * character w 1 (n : K) := by
  simp [evalTerms,character,ZMod.val_natCast,
    show (1 : ZMod 11).val = 1 by decide]

private theorem ten_val_le (v : K) : 10*v.val ≤ 100 := by
  have h := v.val_lt
  omega

private theorem val_le_hundred (v : K) : v.val ≤ 100 := by
  have h := v.val_lt
  omega

/-- Exact first and second integer phases of the native exclusive terms. -/
private theorem exclusive_left_phase (z v h : K) :
    ((z.val*v.val+(100-h.val)+(100-10*v.val) : ℕ) : K) =
      z*v+200+(v-h) := by
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (val_le_hundred h),
    Nat.cast_sub (ten_val_le v), ZMod.natCast_zmod_val,
    Nat.cast_ofNat,show (10 : K) = -1 by decide]
  ring

private theorem exclusive_right_phase (z v h : K) :
    ((z.val*v.val+(100-10*h.val)+(100-v.val) : ℕ) : K) =
      z*v+200-(v-h) := by
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (ten_val_le h),
    Nat.cast_sub (val_le_hundred v), ZMod.natCast_zmod_val,
    Nat.cast_ofNat,show (10 : K) = -1 by decide]
  ring

/-- Original sparse term-list readback, retaining the common phase. -/
theorem nested_exclusive_read {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (h z v : K) :
    evalTerms w (exclusiveTerms v h (-1) 1 z) =
      (2 * character w 1 (200 : K)) *
        (w8NestedSine w (v-h) * character w 1 (z*v)) := by
  simp only [exclusiveTerms,show (1 : K).val=1 by decide,
    show (-1 : K).val=10 by decide,one_mul]
  change evalTerms w
      ([(z.val*v.val+(100-h.val)+(100-10*v.val),2)] ++
       [(z.val*v.val+(100-10*h.val)+(100-v.val),-2)]) = _
  rw [eval_append, eval_single_as_character, eval_single_as_character,
    exclusive_left_phase, exclusive_right_phase]
  rw [sub_eq_add_neg (z*v+200) (v-h)]
  simp only [character_add hw, w8NestedSine, Int.cast_neg, Int.cast_ofNat]
  ring

/-- Four character columns followed by a zero column. -/
@[expose] def w8NestedBase (w : ℂ) (z : Fin 5 → K) (a : Fin 4 → K) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => Fin.lastCases 0 (fun k => character w 1 (z i*a k)) j

/-- The actual five-point Fourier minor, with v appended after the four
fixed omitted keys and no reordering or normalization of the row array. -/
@[expose] def w8NestedMinor (w : ℂ) (z : Fin 5 → K) (a : Fin 4 → K)
    (v : K) : ℂ :=
  ((w8NestedBase w z a).updateCol (Fin.last 4)
    (fun i => character w 1 (z i*v))).det

theorem w8_nested_minor_literal (w : ℂ) (z : Fin 5 → K) (a : Fin 4 → K)
    (v : K) :
    w8NestedMinor w z a v =
      Matrix.det (fun i j : Fin 5 =>
        character w 1 (z i * Fin.lastCases v a j)) := by
  unfold w8NestedMinor
  apply congrArg Matrix.det
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [Matrix.updateCol_self, Fin.lastCases_last]
  · have ne := (by decide : ∀ k : Fin 4, k.castSucc ≠ Fin.last 4) k
    simp only [Matrix.updateCol_ne ne, w8NestedBase, Fin.lastCases_castSucc]

/-- Sum of the two minors at opposite unit arguments weighted by character differences. -/
@[expose] def w8NestedAnalyticSum (w : ℂ) (h : K)
    (z : Fin 5 → K) (a : Fin 4 → K) : ℂ :=
  w8NestedSine w (-1-h) * w8NestedMinor w z a (-1) +
    w8NestedSine w (1-h) * w8NestedMinor w z a 1

private theorem nested_border_update {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (h : K) (z : Fin 5 → K) (a : Fin 4 → K) :
    (nestedCircularBorder h z a).map (evalTerms w) =
      (w8NestedBase w z a).updateCol (Fin.last 4)
        (fun i => (2 * character w 1 (200 : K)) *
          (w8NestedSine w (-1-h) * character w 1 (z i*(-1)) +
            w8NestedSine w (1-h) * character w 1 (z i*1))) := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change evalTerms w
      (exclusiveTerms (-1) h (-1) 1 (z i) ++
       exclusiveTerms 1 h (-1) 1 (z i)) = _
    rw [eval_append,nested_exclusive_read hw,nested_exclusive_read hw]
    simp [Matrix.updateCol]
    ring
  · have ne := (by decide : ∀ k : Fin 4, k.castSucc ≠ Fin.last 4) k
    simp only [Matrix.map_apply, nestedCircularBorder, Fin.lastCases_castSucc,
      Matrix.updateCol_ne ne,w8NestedBase]
    rw [eval_single_as_character]
    simp [Nat.cast_mul]

/-- Exact primitive-root interpretation of the original uncorrected
nested circular border, via last-column multilinearity. -/
theorem nested_border_det_read {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (h : K) (z : Fin 5 → K) (a : Fin 4 → K) :
    ((nestedCircularBorder h z a).map (evalTerms w)).det =
      (2 * character w 1 (200 : K)) * w8NestedAnalyticSum w h z a := by
  let c := 2 * character w 1 (200 : K)
  let m (i : Fin 5) := character w 1 (z i*(-1))
  let n (i : Fin 5) := character w 1 (z i*1)
  rw [nested_border_update hw]
  have col : (fun i => c *
      (w8NestedSine w (-1-h) * m i+w8NestedSine w (1-h) * n i)) =
      (c*w8NestedSine w (-1-h)) • m + (c*w8NestedSine w (1-h)) • n := by
    funext i
    change c*(w8NestedSine w (-1-h)*m i+w8NestedSine w (1-h)*n i) =
      c*w8NestedSine w (-1-h)*m i+c*w8NestedSine w (1-h)*n i
    ring
  change ((w8NestedBase w z a).updateCol (Fin.last 4) _).det = _
  rw [show (fun i => (2*character w 1 (200 : K)) *
      (w8NestedSine w (-1-h)*character w 1 (z i*(-1)) +
       w8NestedSine w (1-h)*character w 1 (z i*1))) =
      (c*w8NestedSine w (-1-h)) • m +
        (c*w8NestedSine w (1-h)) • n from col]
  rw [Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
    Matrix.det_updateCol_smul]
  change c*w8NestedSine w (-1-h)*w8NestedMinor w z a (-1) +
    c*w8NestedSine w (1-h)*w8NestedMinor w z a 1 = _
  unfold w8NestedAnalyticSum
  ring

/-- The primitive determinant condition in the analytic proof is exactly
the original nested integer condition on its actual ascending arrays. -/
theorem nested_integer_zero_iff_analytic_at {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (A : OneRepeatNormalizedChart) (hz : A.Z.card=5) (ha : A.H.card=4) :
    A.nestedIntegerZero ↔
      w8NestedAnalyticSum w A.h
        (fun i => (ascendingKeys A.Z hz i).val)
        (fun j => (ascendingKeys A.H ha j).val) = 0 := by
  have wn : w ≠ 0 := by
    intro e
    have hp := hw.pow_eq_one
    rw [e] at hp
    norm_num at hp
  have phase : (2:ℂ) * character w 1 (200:K) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    unfold character
    exact pow_ne_zero _ (pow_ne_zero _ wn)
  constructor
  · rintro ⟨hz',ha',zero⟩
    have dz := (det_zero_iff hw 5
      (nestedCircularBorder A.h
        (fun i => (ascendingKeys A.Z hz i).val)
        (fun j => (ascendingKeys A.H ha j).val))).mpr zero
    rw [nested_border_det_read hw] at dz
    exact (mul_eq_zero.mp dz).resolve_left phase
  · intro zero
    refine ⟨hz,ha,(det_zero_iff hw 5 _).mp ?_⟩
    rw [nested_border_det_read hw,zero,mul_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
end
