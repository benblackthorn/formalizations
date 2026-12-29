module

public import RFW8CircularTermBank
public import RFCentralUniversalFourierFour
import RFW8QuartetOddBankActual
import RFW8PrimeBankReadIdentity

public section

noncomputable section
namespace RF.Central11.CoefficientSaturation

open scoped BigOperators
open RF.CyclicRootRoles.At22.OneRepeatCircular
  (Terms bucket evalTerms detTerms eval_detTerms)

/-- Four actual monomial columns and an arbitrary signed term-list
last column. This is the common historical circular border shape. -/
@[expose] def w8TermBorder (z : Fin 5 → ZMod 11) (a : Fin 4 → ZMod 11)
    (t : Fin 5 → Terms) : Matrix (Fin 5) (Fin 5) Terms :=
  fun i j => Fin.lastCases (t i) (fun k => [((z i).val * (a k).val,1)]) j

private theorem w8_first_four_read (q : ℂ) (z : Fin 5 → ZMod 11)
    (a : Fin 4 → ZMod 11) (t : Fin 5 → Terms) (i : Fin 5) (j : Fin 4) :
    ((w8TermBorder z a t).map (evalTerms q)) i j.castSucc =
      character q 1 (z i * a j) := by
  simp [w8TermBorder, evalTerms, character, ZMod.val_mul,
    show (1 : ZMod 11).val = 1 by decide]

/-- The augmentation of every such five-column determinant is zero:
the first four columns all evaluate to ones. -/
theorem w8_term_border_sum_zero (q : ℂ) (z : Fin 5 → ZMod 11)
    (a : Fin 4 → ZMod 11) (t : Fin 5 → Terms) :
    ∑ v, w8CircularBank (detTerms 5 (w8TermBorder z a t)) v = 0 := by
  have hz : read q (w8CircularBank (detTerms 5 (w8TermBorder z a t))) 0 = 0 := by
    rw [w8_read_circular_bank_zero, eval_detTerms 1 (by simp)]
    apply Matrix.det_zero_of_column_eq (show (0 : Fin 5) ≠ 1 by decide)
    intro i
    change evalTerms (1 : ℂ) [((z i).val * (a 0).val,1)] =
      evalTerms (1 : ℂ) [((z i).val * (a 1).val,1)]
    simp [evalTerms]
  rw [read_zero] at hz
  exact_mod_cast hz

private def w8Base (q : ℂ) (z : Fin 5 → ZMod 11)
    (a : Fin 4 → ZMod 11) : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => Fin.lastCases 0 (fun k => evalTerms q [((z i).val*(a k).val,1)]) j

private theorem w8_eval_border_update (q : ℂ) (z : Fin 5 → ZMod 11)
    (a : Fin 4 → ZMod 11) (t : Fin 5 → Terms) :
    (w8TermBorder z a t).map (evalTerms q) =
      (w8Base q z a).updateCol (Fin.last 4) (fun i => evalTerms q (t i)) := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [w8TermBorder, Matrix.map_apply, Fin.lastCases_last, Matrix.updateCol_self]
  · have ne : k.castSucc ≠ Fin.last 4 :=
      (by decide : ∀ j : Fin 4, j.castSucc ≠ Fin.last 4) k
    simp only [w8TermBorder, Matrix.map_apply, Fin.lastCases_castSucc,
      Matrix.updateCol_ne ne, w8Base]

/-- Additivity in the genuine last column gives the even main column
and the eleven-scaled correction column, without checking any masks. -/
theorem w8_term_border_split {q : ℂ} (hq : IsPrimitiveRoot q 11)
    (z : Fin 5 → ZMod 11) (a : Fin 4 → ZMod 11)
    (full main corr : Fin 5 → Terms)
    (entry : ∀ i, evalTerms q (full i) = 2*evalTerms q (main i) +
      11*evalTerms q (corr i)) :
    read q (w8CircularBank (detTerms 5 (w8TermBorder z a full))) 1 =
      2*read q (w8CircularBank (detTerms 5 (w8TermBorder z a main))) 1 +
      11*read q (w8CircularBank (detTerms 5 (w8TermBorder z a corr))) 1 := by
  simp only [w8_read_circular_bank_one, eval_detTerms q hq.pow_eq_one,
    w8_eval_border_update]
  have col : (fun i => evalTerms q (full i)) =
      (2 : ℂ) • (fun i => evalTerms q (main i)) +
      (11 : ℂ) • (fun i => evalTerms q (corr i)) := funext entry
  rw [col, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
    Matrix.det_updateCol_smul]

/-- The complete signed, shifted four-minor coefficient bank of a
single literal correction monomial. -/
theorem w8_single_correction_bank {q : ℂ} (hq : IsPrimitiveRoot q 11)
    (z : Fin 5 → ZMod 11) (a : Fin 4 → ZMod 11) (t : Fin 5 → Terms)
    (i₀ : Fin 5) (r : ℕ) (s : ℤ)
    (hit : t i₀ = [(r,s)]) (off : ∀ i, i ≠ i₀ → t i = []) :
    w8CircularBank (detTerms 5 (w8TermBorder z a t)) =
      fun j => ((-1 : ℤ)^((i₀ : ℕ)+(Fin.last 4 : Fin 5).val) * s) *
        minorBank (fun i => z (i₀.succAbove i)) a (j-(r : ZMod 11)) := by
  let M := (w8TermBorder z a t).map (evalTerms q)
  let z' := fun i : Fin 4 => z (i₀.succAbove i)
  let f := minorBank z' a
  let δ : ZMod 11 := r
  let ε : ℤ := (-1)^((i₀ : ℕ)+(Fin.last 4 : Fin 5).val) * s
  let g (j : ZMod 11) : ℤ := ε * f (j-δ)
  have shift_read (k : ZMod 11) :
      read q g k = (ε : ℂ)*character q k δ*read q f k := by
    unfold read
    calc
      _ = ∑ j : ZMod 11, character q k (j+δ)*(g (j+δ) : ℂ) := by
        symm
        exact Fintype.sum_equiv (Equiv.addRight δ) _ _ (fun _ => rfl)
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        change character q k (j+δ)*((ε*f (j+δ-δ) : ℤ) : ℂ) =
          (ε : ℂ)*character q k δ*(character q k j*(f j : ℂ))
        rw [add_sub_cancel_right, character_add hq, Int.cast_mul]
        ring
  have minor_read :
      (M.submatrix i₀.succAbove (Fin.last 4).succAbove).det = read q f 1 := by
    change _ = read q (minorBank z' a) 1
    rw [minor_bank_read hq]
    apply congrArg Matrix.det
    ext i j
    have last : (Fin.last 4).succAbove j = j.castSucc :=
      (by decide : ∀ j : Fin 4, (Fin.last 4).succAbove j = j.castSucc) j
    change M (i₀.succAbove i) ((Fin.last 4).succAbove j) = _
    rw [last]
    exact w8_first_four_read q z a t _ _
  have hdet : M.det = (ε : ℂ)*character q 1 δ*read q f 1 := by
    rw [Matrix.det_succ_column _ (Fin.last 4), Finset.sum_eq_single i₀]
    · have main : M i₀ (Fin.last 4) = (s : ℂ)*character q 1 δ := by
        change evalTerms q (t i₀) = _
        rw [hit]
        simp [evalTerms, character, δ, ZMod.val_natCast,
          show (1 : ZMod 11).val = 1 by decide]
      rw [main, minor_read]
      simp only [ε, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      ring
    · intro i _ hi
      have zero : M i (Fin.last 4) = 0 := by
        change evalTerms q (t i) = 0
        rw [off i hi]
        rfl
      rw [zero, mul_zero, zero_mul]
    · simp
  let e := w8CircularBank (detTerms 5 (w8TermBorder z a t))
  have at1 : read q e 1 = read q g 1 := by
    change read q (w8CircularBank (detTerms 5 (w8TermBorder z a t))) 1 = _
    rw [w8_read_circular_bank_one, eval_detTerms q hq.pow_eq_one]
    exact hdet.trans (shift_read 1).symm
  have at0 : read q e 0 = read q g 0 := by
    have he : read q e 0 = 0 := by
      rw [read_zero, show (∑ i, e i) = 0 from w8_term_border_sum_zero q z a t]
      simp
    have hf : read q f 0 = 0 := by
      rw [minor_bank_read hq]
      apply Matrix.det_zero_of_column_eq (show (0 : Fin 4) ≠ 1 by decide)
      intro i
      simp [character]
    rw [he, shift_read, hf, mul_zero]
  have equal := w8_bank_equal_of_two_reads hq e g at0 at1
  exact equal

/-- One signed unit monomial in the correction column exposes the
actual four-by-four cofactor after Laplace expansion. -/
theorem w8_single_correction_signed_unit {q : ℂ} (hq : IsPrimitiveRoot q 11)
    (z : Fin 5 → ZMod 11) (a : Fin 4 → ZMod 11) (t : Fin 5 → Terms)
    (hz : Function.Injective z) (ha : Function.Injective a)
    (i₀ : Fin 5) (r : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hit : t i₀ = [(r,s)]) (off : ∀ i, i ≠ i₀ → t i = []) :
    ∃ j, w8CircularBank (detTerms 5 (w8TermBorder z a t)) j = 1 ∨
      w8CircularBank (detTerms 5 (w8TermBorder z a t)) j = -1 := by
  let z' := fun i : Fin 4 => z (i₀.succAbove i)
  have inj : Function.Injective z' :=
    hz.comp ((by decide : ∀ i : Fin 5,Function.Injective i.succAbove) i₀)
  obtain ⟨j,hj⟩ := w8_quartet_bank_signed_unit hq z' a inj ha
  let ε : ℤ := (-1)^((i₀ : ℕ)+(Fin.last 4 : Fin 5).val) * s
  let δ : ZMod 11 := r
  have sign : ε = 1 ∨ ε = -1 := by
    rcases hs with hs | hs <;> fin_cases i₀ <;> norm_num [ε,hs]
  have equal := congrFun (w8_single_correction_bank hq z a t i₀ r s hit off) (j+δ)
  change _ = ε * minorBank z' a (j+δ-δ) at equal
  rw [add_sub_cancel_right] at equal
  refine ⟨j+δ,?_⟩
  rw [equal]
  rcases sign with h | h <;> rcases hj with u | u <;> simp [h,u]

/-- Integer cyclic coefficient additivity in the actual last column,
derived by primitive evaluation and the common zero augmentation. -/
theorem w8_term_border_append_bank {q : ℂ} (hq : IsPrimitiveRoot q 11)
    (z : Fin 5 → ZMod 11) (a : Fin 4 → ZMod 11) (t u : Fin 5 → Terms) :
    w8CircularBank (detTerms 5 (w8TermBorder z a (fun i => t i ++ u i))) =
      fun j => w8CircularBank (detTerms 5 (w8TermBorder z a t)) j +
        w8CircularBank (detTerms 5 (w8TermBorder z a u)) j := by
  let B (v : Fin 5 → Terms) := w8CircularBank (detTerms 5 (w8TermBorder z a v))
  have add_read (v w : ZMod 11 → ℤ) (k : ZMod 11) :
      read q (fun j => v j+w j) k = read q v k+read q w k := by
    unfold read
    simp only [Int.cast_add,mul_add,Finset.sum_add_distrib]
  apply w8_bank_equal_of_two_reads hq
  · change read q (B (fun i => t i ++ u i)) 0 =
      read q (fun j => B t j+B u j) 0
    rw [add_read,read_zero,read_zero,read_zero,
      show (∑ j,B (fun i => t i ++ u i) j) = 0 from w8_term_border_sum_zero q z a _,
      show (∑ j,B t j) = 0 from w8_term_border_sum_zero q z a _,
      show (∑ j,B u j) = 0 from w8_term_border_sum_zero q z a _]
    simp
  · change read q (B (fun i => t i ++ u i)) 1 =
      read q (fun j => B t j+B u j) 1
    rw [add_read]
    simp only [B,w8_read_circular_bank_one,eval_detTerms q hq.pow_eq_one,
      w8_eval_border_update,RF.CyclicRootRoles.At22.OneRepeatCircular.eval_append]
    have add_col : (fun i => evalTerms q (t i)+evalTerms q (u i)) =
        (fun i => evalTerms q (t i))+(fun i => evalTerms q (u i)) := rfl
    rw [add_col,Matrix.det_updateCol_add]

/-- The exact primitive border cannot vanish when its correction column
is a single signed unit at one row and its main column is even. -/
theorem w8_single_correction_excludes_zero {q : ℂ} (hq : IsPrimitiveRoot q 11)
    (z : Fin 5 → ZMod 11) (a : Fin 4 → ZMod 11)
    (full main corr : Fin 5 → Terms)
    (entry : ∀ i, evalTerms q (full i) = 2*evalTerms q (main i) +
      11*evalTerms q (corr i))
    (hz : Function.Injective z) (ha : Function.Injective a)
    (i₀ : Fin 5) (r : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hit : corr i₀ = [(r,s)]) (off : ∀ i, i ≠ i₀ → corr i = []) :
    ¬ RF.CyclicRootRoles.At22.OneRepeatCircular.constantBuckets
      (detTerms 5 (w8TermBorder z a full)) := by
  intro h
  let e := w8CircularBank (detTerms 5 (w8TermBorder z a corr))
  let m := w8CircularBank (detTerms 5 (w8TermBorder z a main))
  let s' (j : ZMod 11) : ℤ := -m j
  have es := w8_term_border_sum_zero q z a corr
  have ms : ∑ j, s' j = 0 := by
    change (∑ j, -m j) = 0
    rw [Finset.sum_neg_distrib, show (∑ j, m j) = 0 from
      w8_term_border_sum_zero q z a main, neg_zero]
  have unit := w8_single_correction_signed_unit hq z a corr hz ha i₀ r s hs hit off
  have zero : read q (w8CircularBank (detTerms 5 (w8TermBorder z a full))) 1 = 0 := by
    rw [w8_read_circular_bank_one]
    exact (RF.CyclicRootRoles.At22.OneRepeatCircular.evalTerms_eq_zero_iff hq _).mpr h
  have split := w8_term_border_split hq z a full main corr entry
  rw [zero] at split
  have neg_read : read q s' 1 = -read q m 1 := by
    unfold read
    simp only [s', Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
  apply w8_no_eleven_two_cancellation hq e s' es ms unit
  rw [neg_read]
  change 11*read q (w8CircularBank (detTerms 5 (w8TermBorder z a corr))) 1 =
    2 * -read q (w8CircularBank (detTerms 5 (w8TermBorder z a main))) 1
  calc
    _ = (2*read q m 1 + 11*read q e 1) - 2*read q m 1 := by ring
    _ = 0 - 2*read q m 1 := by rw [← split]
    _ = _ := by ring

end RF.Central11.CoefficientSaturation
end
