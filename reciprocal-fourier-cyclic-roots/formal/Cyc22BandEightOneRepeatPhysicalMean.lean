module

public import Cyc22BandEightOneRepeatIntegralOrder
public import Cyc22BandEightOneRepeatPhysicalGrades11And12
public import Cyc22ZeroRepeatPhysicalPairedVanishing
public import Cyc22ZeroRepeatExpPhysicalLong

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open Matrix Polynomial
open scoped BigOperators
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
open ZeroRepeat (inverseEvaluationRoot inverseEvaluationRoot_primitive)
open RF.CyclicRootRoles.At22.ZeroRepeat

noncomputable section

private theorem short_reduce_low (h l r v : K) :
    X^9 ∣ reduce11 (borderShort integralExpLift h l r v) -
      oneRepeatShortW l r h v := by
  apply X_pow_dvd_iff.mpr
  intro d hd
  have product_bound (a b : K) : a.val*b.val ≤ 100 := by
    have a₀ : a.val ≤ 10 := by have := a.val_lt; omega
    have b₀ : b.val ≤ 10 := by have := b.val_lt; omega
    exact Nat.mul_le_mul a₀ b₀
  have exponent (a b c e : K) :
      (((100-a.val*b.val)+(100-c.val*e.val) : ℕ) : K) = 200-a*b-c*e := by
    rw [Nat.cast_add,Nat.cast_sub (product_bound a b),Nat.cast_sub (product_bound c e)]
    simp only [Nat.cast_mul,ZMod.natCast_zmod_val]
    ring
  simp only [borderShort,clearPhase,map_sub,map_mul,map_pow,integralExpLift_reduce,coeff_sub,
    oneRepeatShortW]
  rw [← pow_add,← pow_add,expPoly8_pow_coeff _ hd,
    expPoly8_pow_coeff _ hd,exponent,exponent]
  exact sub_self _

private theorem short_reduced_order (h l r v : K) :
    X ∣ reduce11 (borderShort integralExpLift h l r v) := by
  rw [X_dvd_iff,coeff_zero_eq_eval_zero]
  simp [reduce11,borderShort,clearPhase,integralExpLift_at_zero]

private theorem mapped_long_read {Z H : Finset K}
    (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) (v : K) :
    reduce11 (Matrix.det (fun i j : Fin 5 => longPower integralExpLift (z i).val
      (Fin.lastCases v (fun k => (a k).val) j))) =
      (physicalLongAfter (fun i => (z i).val)
        (oneRepeatLongKeys (fun k => (a k).val) v)).det := by
  change (Polynomial.mapRingHom (Int.castRingHom K)) _ = _
  erw [RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  change reduce11 (longPower integralExpLift (z i).val
    (Fin.lastCases v (fun k => (a k).val) j)) = _
  simp only [longPower,map_pow,integralExpLift_reduce,physicalLongAfter,oneRepeatLongKeys]

private theorem one_term_difference {Z H : Finset K}
    (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) (h l r v : K) :
    X^16 ∣ (C 2 * reduce11 (borderShort integralExpLift h l r v) *
      (physicalLongAfter (fun i => (z i).val)
        (oneRepeatLongKeys (fun k => (a k).val) v)).det) -
      oneRepeatExpMainTermW (fun i => (z i).val) (fun k => (a k).val) l r h v := by
  let L := oneRepeatLongKeys (fun k => (a k).val) v
  let A := (physicalLongAfter (fun i => (z i).val) L).det
  let B := (exp8 (fun i => (z i).val) L).det
  let s := reduce11 (borderShort integralExpLift h l r v)
  let t := oneRepeatShortW l r h v
  have nearA : X^15 ∣ A-B := physicalLong_det_difference _ _
  have nearS : X^9 ∣ s-t := short_reduce_low h l r v
  have ordS : X ∣ s := short_reduced_order h l r v
  have ordB : X^10 ∣ B := exp8_det_order _ _
  have one : X^16 ∣ s*(A-B) := by
    change X^(1+15) ∣ _
    rw [pow_add,pow_one]
    exact mul_dvd_mul ordS nearA
  have two : X^16 ∣ (s-t)*B := by
    apply dvd_trans (pow_dvd_pow X (by decide : 16 ≤ 9+10))
    rw [pow_add]
    exact mul_dvd_mul nearS ordB
  change X^16 ∣ C 2*s*A-C 2*B*t
  rw [show C (2 : K)*s*A-C 2*B*t = C 2*(s*(A-B)+(s-t)*B) by ring]
  exact dvd_mul_of_dvd_right (dvd_add one two) _

/-- At the exact original cleared-W reduction, the discarded correction is
order sixteen and the native sum uses precisely the two unshared N labels. -/
theorem integralBordered_main_compare {Z H : Finset K}
    (N : Finset K) (h l r : K) (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) :
    X^16 ∣ (reduce11 (integralBordered N h l r z a).det).comp (expPoly8 1) -
      ∑ v ∈ N.erase h,
        oneRepeatExpMainTermW (fun i => (z i).val) (fun k => (a k).val) l r h v := by
  obtain ⟨D,hD,split⟩ := integralBordered_comp_split integralExpLift
    integralExpLift_at_zero N h l r z a
  have shift := congrArg reduce11 split
  have mapD : X^16 ∣ reduce11 D := by
    obtain ⟨E,hE⟩ := hD
    exact ⟨reduce11 E,by simp [hE,reduce11]⟩
  change reduce11 ((integralBordered N h l r z a).det.comp integralExpLift) = _ at shift
  have mapComp (P : ℤ[X]) :
      reduce11 (P.comp integralExpLift) = (reduce11 P).comp (expPoly8 1) := by
    change (P.comp integralExpLift).map (Int.castRingHom K) = _
    rw [Polynomial.map_comp]
    change (reduce11 P).comp (reduce11 integralExpLift) = _
    rw [integralExpLift_reduce]
  rw [mapComp] at shift
  change _ = (Polynomial.mapRingHom (Int.castRingHom K)) (_ + D) at shift
  simp only [map_add,map_sum,map_mul,map_ofNat] at shift
  change _ = (∑ v ∈ N.erase h, 2*reduce11 (borderShort integralExpLift h l r v) *
    reduce11 (Matrix.det (fun i j : Fin 5 => longPower integralExpLift (z i).val
      (Fin.lastCases v (fun k => (a k).val) j)))) + reduce11 D at shift
  simp only [mapped_long_read] at shift
  rw [shift,add_sub_right_comm,← Finset.sum_sub_distrib]
  apply dvd_add _ mapD
  apply Finset.dvd_sum
  intro v _
  simpa only [map_ofNat] using one_term_difference z a h l r v

/-- Actual positive membership implies the original cleared-W main sum
has vanishing absolute grades through fifteen. -/
theorem positive_W_main_low
    (q : C22ProjectiveRoot) {U V : Shore} (positive : (U,V) ∈ positiveSites q 8 8)
    (α β : Fin 2) (h l r : K) (lr : l ≠ r)
    (short : keys U (AdjFold.Twelve.opp α) = {l,r})
    (shared : keys V β ∩ keys V (AdjFold.Twelve.opp β) = {h})
    (z : Fin 5 ≃ ↥((keys U α)ᶜ))
    (a : Fin 4 ≃ ↥(ZeroRepeat.omittedCols (keys V β) (keys V (AdjFold.Twelve.opp β))))
    {d : ℕ} (hd : d < 16) :
    (∑ v ∈ (keys V (AdjFold.Twelve.opp β)).erase h,
      oneRepeatExpMainTermW (fun i => (z i).val) (fun k => (a k).val) l r h v).coeff d = 0 := by
  let N := keys V (AdjFold.Twelve.opp β)
  let P := (integralBordered N h l r z a).det
  obtain ⟨R,hR⟩ := integralBordered_factor N h l r z a
  have hzero : aeval (inverseEvaluationRoot q) P = 0 :=
    integralBordered_eval_zero_of_positive q positive α β h l r lr short shared z a
  obtain ⟨E,hE⟩ := expPoly8_one_displacement
  have large : X^21 ∣ (reduce11 P).comp (expPoly8 1) := by
    rw [← taylor_reduce_displacement P E hE]
    exact RF.CyclicRootRoles.At22.ZeroRepeatPhysicalComposition.translated_comp_dvd
      (inverseEvaluationRoot_primitive q) hR hzero E
  have leftzero := X_pow_dvd_iff.mp large d (lt_trans hd (by decide : 16 < 21))
  have hc := X_pow_dvd_iff.mp (integralBordered_main_compare N h l r z a) d hd
  rw [coeff_sub] at hc
  exact (sub_eq_zero.mp hc).symm.trans leftzero

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
