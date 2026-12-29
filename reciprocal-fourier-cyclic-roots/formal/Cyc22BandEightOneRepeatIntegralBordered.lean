module

public import Cyc22BandEightOneRepeatBordered
public import Cyc22ZeroRepeatPhysicalIntegralEvaluation

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open Matrix Polynomial
open scoped BigOperators
open AdjFold.Twelve (phase signal)
open ZeroRepeat (inverseEvaluationRoot inverseEvaluationRoot_primitive inverse_phase_product_nat
  cleared_phase_product correction_at_inverse_root)
open RF.CyclicRootRoles.At22.ZeroRepeat (elevenCorrection shiftedCorrection
  integral_correction_comp)

noncomputable section

/-- Nonnegative exponents; each shift is one hundred minus a product of
actual 0..10 representatives. The same X^200 is used for the entire
bordered column, never for changing relative weights. -/
@[expose] def clearPhase (S : ℤ[X]) (a b : K) : ℤ[X] := S^(100-a.val*b.val)
/-- Power of the phase base at a long row-column product. -/
@[expose] def longPower (S : ℤ[X]) (z v : K) : ℤ[X] := S^(z.val*v.val)

/-- Alternating product of cleared phases for the two short positions. -/
@[expose] def borderShort (S : ℤ[X]) (h l r v : K) : ℤ[X] :=
  clearPhase S r h * clearPhase S l v - clearPhase S l h * clearPhase S r v

/-- Endpoint correction using the phase at the opposite endpoint. -/
@[expose] def borderCorrectionBasis (S : ℤ[X]) (h l r z : K) : ℤ[X] :=
  if z = l then clearPhase S r h else if z = r then -clearPhase S l h else 0

/-- Border sum over the short keys other than the repeated key. -/
@[expose] def borderMain (S : ℤ[X]) (N : Finset K) (h l r z : K) : ℤ[X] :=
  ∑ v ∈ N.erase h, 2*longPower S z v*borderShort S h l r v

/-- Four original H columns followed by the single actual corrected border.
The two equal-residue physical h columns were eliminated only after their
different original signed equations, as in the bordered kernel receiver. -/
@[expose] def integralBordered {Z H : Finset K} (N : Finset K)
    (h l r : K) (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) :
    Matrix (Fin 5) (Fin 5) ℤ[X] :=
  fun i j => Fin.lastCases
    (borderMain X N h l r (z i).val + shiftedCorrection X 100 *
      borderCorrectionBasis X h l r (z i).val)
    (fun k => longPower X (z i).val (a k).val) j

private theorem shortBasis_signal (q : C22ProjectiveRoot) (l r h v : K) (lr : l ≠ r) :
    signal q (shortBasis q l r h) v =
      phase q (r*h)*phase q (l*v)-phase q (l*h)*phase q (r*v) := by
  classical
  have trim : (∑ x ∈ ({l,r} : Finset K), shortBasis q l r h x*phase q (x*v)) =
      ∑ x : K, shortBasis q l r h x*phase q (x*v) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    simp [shortBasis,show x ≠ l from fun e => hx (by simp [e]),
      show x ≠ r from fun e => hx (by simp [e])]
  rw [signal,← trim,Finset.sum_insert (by simpa using lr),Finset.sum_singleton]
  simp [shortBasis,Ne.symm lr,sub_eq_add_neg]

private theorem clear_eval (q : C22ProjectiveRoot) (a b : K) :
    aeval (inverseEvaluationRoot q) (clearPhase X a b) =
      inverseEvaluationRoot q^100*phase q (a*b) := by
  simpa only [clearPhase,map_pow,aeval_X] using cleared_phase_product q a b

private theorem long_eval (q : C22ProjectiveRoot) (z v : K) :
    aeval (inverseEvaluationRoot q) (longPower X z v) = phase q (-(z*v)) := by
  simpa only [longPower,map_pow,aeval_X] using (inverse_phase_product_nat q z v).symm

private theorem short_eval (q : C22ProjectiveRoot) (l r h v : K) (lr : l ≠ r) :
    aeval (inverseEvaluationRoot q) (borderShort X h l r v) =
      inverseEvaluationRoot q^200 * signal q (shortBasis q l r h) v := by
  rw [borderShort,map_sub,map_mul,map_mul,clear_eval,clear_eval,clear_eval,clear_eval,
    shortBasis_signal q l r h v lr]
  ring

private theorem basis_eval (q : C22ProjectiveRoot) (l r h z : K) :
    aeval (inverseEvaluationRoot q) (borderCorrectionBasis X h l r z) =
      inverseEvaluationRoot q^100 * shortBasis q l r h z := by
  classical
  unfold borderCorrectionBasis shortBasis
  split_ifs <;> simp [clear_eval]

private theorem shifted_eval (q : C22ProjectiveRoot) :
    aeval (inverseEvaluationRoot q) (shiftedCorrection (X : ℤ[X]) 100) =
      (-11 : ℂ)*inverseEvaluationRoot q^100 := by
  rw [← integral_correction_comp,comp_X,map_mul,map_pow,aeval_X,correction_at_inverse_root]
  ring

theorem border_column_eval (q : C22ProjectiveRoot) (N : Finset K) (h l r z : K) (lr : l ≠ r) :
    aeval (inverseEvaluationRoot q)
      (borderMain X N h l r z + shiftedCorrection X 100 * borderCorrectionBasis X h l r z) =
      inverseEvaluationRoot q^200 *
        ((∑ v ∈ N.erase h, 2*signal q (shortBasis q l r h) v*phase q (-(z*v))) -
           11*shortBasis q l r h z) := by
  rw [map_add,map_mul,shifted_eval,basis_eval,borderMain,map_sum]
  simp only [map_mul,map_ofNat,long_eval,short_eval q l r h _ lr]
  rw [mul_sub,Finset.mul_sum]
  have hs :
      (∑ v ∈ N.erase h, 2*phase q (-(z*v)) *
        (inverseEvaluationRoot q^200*signal q (shortBasis q l r h) v)) =
      ∑ v ∈ N.erase h, inverseEvaluationRoot q^200 *
        (2*signal q (shortBasis q l r h) v*phase q (-(z*v))) := by
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs]
  ring

/-- Literal specialization on the same original primitive inverse root.
Only the original bordered column is scaled, by one nonzero common factor. -/
theorem integralBordered_eval {Z H : Finset K}
    (q : C22ProjectiveRoot) (N : Finset K) (h l r : K) (lr : l ≠ r)
    (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) :
    (integralBordered N h l r z a).map (aeval (inverseEvaluationRoot q)).toRingHom =
      fun i j => Fin.lastCases
        (inverseEvaluationRoot q^200*borderedEntry q Z H N h l r (z i) (.inr ()))
        (fun k => borderedEntry q Z H N h l r (z i) (.inl (a k))) j := by
  apply Matrix.ext
  intro i j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · exact border_column_eval q N h l r (z i).val lr
  · simpa [integralBordered, Matrix.map_apply, borderedEntry] using
      long_eval q (z i).val (a k).val

/-- Explicit tagged order used by the actual integral border, not an
equivalence to the untagged union of H with a physical coordinate. -/
@[expose] noncomputable def originalBorderOrder {H : Finset K} (a : Fin 4 ≃ ↥H) :
    Fin 5 ≃ (↥H ⊕ Unit) := by
  let f : Fin 5 → ↥H ⊕ Unit := Fin.lastCases (.inr ()) (fun k => .inl (a k))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j eq
    revert eq
    refine Fin.lastCases ?_ (fun k => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun d => ?_) j
      intro h
      simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact (Sum.inr_ne_inl h).elim
    · refine Fin.lastCases ?_ (fun d => ?_) j
      · intro h
        simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact (Sum.inl_ne_inr h).elim
      · intro h
        simp [f] at h
        rw [h]
  · rintro (v | u)
    · obtain ⟨k,rfl⟩ := a.surjective v
      exact ⟨k.castSucc,by simp [f]⟩
    · cases u
      exact ⟨Fin.last 4,rfl⟩

/-- Evaluate the actual integer determinant: only the fifth column was
cleared, so there is exactly one nonzero factor W^200, not its fifth power. -/
theorem integralBordered_eval_det {Z H : Finset K}
    (q : C22ProjectiveRoot) (N : Finset K) (h l r : K) (lr : l ≠ r)
    (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) :
    aeval (inverseEvaluationRoot q) (integralBordered N h l r z a).det =
      Matrix.det (fun i j : Fin 5 => borderedEntry q Z H N h l r (z i)
        (originalBorderOrder a j)) * inverseEvaluationRoot q^200 := by
  change (aeval (inverseEvaluationRoot q)).toRingHom (integralBordered N h l r z a).det = _
  rw [RingHom.map_det]
  change ((integralBordered N h l r z a).map (aeval (inverseEvaluationRoot q)).toRingHom).det = _
  rw [integralBordered_eval q N h l r lr z a]
  let M : Matrix (Fin 5) (Fin 5) ℂ := fun i j =>
    borderedEntry q Z H N h l r (z i) (originalBorderOrder a j)
  let D : Fin 5 → ℂ := Fin.lastCases (inverseEvaluationRoot q^200) (fun _ : Fin 4 => 1)
  have source :
      (fun i j => Fin.lastCases
        (inverseEvaluationRoot q^200*borderedEntry q Z H N h l r (z i) (.inr ()))
        (fun k => borderedEntry q Z H N h l r (z i) (.inl (a k))) j :
        Matrix (Fin 5) (Fin 5) ℂ) = M*Matrix.diagonal D := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal]
    have order (j : Fin 5) : (originalBorderOrder a) j =
        Fin.lastCases (.inr ()) (fun k => .inl (a k)) j := rfl
    simp only [M,D,order]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Fin.lastCases_last, mul_comm]
    · simp only [Fin.lastCases_castSucc, mul_one]
  rw [source,Matrix.det_mul,Matrix.det_diagonal]
  congr 1
  rw [Fin.prod_univ_castSucc]
  simp only [D, Fin.lastCases_last, Fin.lastCases_castSucc, Finset.prod_const_one, one_mul]

/-- Original positivity forces zero of the exact integral determinant at
the same native inverse root; this is ready for normalized cyclotomic grades. -/
theorem integralBordered_eval_zero_of_positive
    (q : C22ProjectiveRoot) {U V : Shore} (positive : (U,V) ∈ positiveSites q 8 8)
    (α β : Fin 2) (h l r : K) (lr : l ≠ r)
    (short : keys U (AdjFold.Twelve.opp α) = {l,r})
    (shared : keys V β ∩ keys V (AdjFold.Twelve.opp β) = {h})
    (z : Fin 5 ≃ ↥((keys U α)ᶜ))
    (a : Fin 4 ≃ ↥(ZeroRepeat.omittedCols (keys V β) (keys V (AdjFold.Twelve.opp β)))) :
    aeval (inverseEvaluationRoot q)
      (integralBordered (keys V (AdjFold.Twelve.opp β)) h l r z a).det = 0 := by
  rw [integralBordered_eval_det q _ h l r lr z a,
    bordered_det_zero_of_positive q positive α β h l r lr short shared z (originalBorderOrder a),
    zero_mul]

theorem border_shift_nonzero (q : C22ProjectiveRoot) :
    inverseEvaluationRoot q^200 ≠ 0 :=
  pow_ne_zero _ ((inverseEvaluationRoot_primitive q).ne_zero (by decide))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
