module

public import Order25GapPairGeneralPacket
import Order25LinesEntries

/-! Compute the pointwise weighted permutation and angular actions in Fourier coordinates. -/

public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapPair.WeightedClock

open Matrix
open scoped ComplexConjugate
open GapData (PhaseTable)
open Projected.General (Rays letter digit_at startRay endRay toll)
open LegendrePairs.Order25.Lines (tone)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

theorem val_inv_mul (w : Fˣ) : ((w⁻¹ : Fˣ) : F) * (w : F) = 1 :=
  congrArg (fun x : Fˣ => (x : F)) (inv_mul_cancel w)

theorem val_mul_inv (w : Fˣ) : (w : F) * ((w⁻¹ : Fˣ) : F) = 1 :=
  congrArg (fun x : Fˣ => (x : F)) (mul_inv_cancel w)

/-- Multiply the inner position by w and retain the outer block label. -/
@[expose] def shoreScale (w : Fˣ) : Equiv.Perm Axis where
  toFun i := (i.1, (w : F) * i.2)
  invFun i := (i.1, ((w⁻¹ : Fˣ) : F) * i.2)
  left_inv i := by
    refine Prod.ext rfl ?_
    change ((w⁻¹ : Fˣ) : F) * ((w : F) * i.2) = i.2
    rw [← mul_assoc, val_inv_mul, one_mul]
  right_inv i := by
    refine Prod.ext rfl ?_
    change (w : F) * (((w⁻¹ : Fˣ) : F) * i.2) = i.2
    rw [← mul_assoc, val_mul_inv, one_mul]

/-- Multiply both Fourier frequencies by the same nonzero factor w. -/
@[expose] def freqScale (w : Fˣ) : Equiv.Perm Axis where
  toFun p := ((w : F) * p.1, (w : F) * p.2)
  invFun p := (((w⁻¹ : Fˣ) : F) * p.1, ((w⁻¹ : Fˣ) : F) * p.2)
  left_inv p := by
    apply Prod.ext <;> change ((w⁻¹ : Fˣ) : F) * ((w : F) * _) = _ <;>
      rw [← mul_assoc, val_inv_mul, one_mul]
  right_inv p := by
    apply Prod.ext <;> change (w : F) * (((w⁻¹ : Fˣ) : F) * _) = _ <;>
      rw [← mul_assoc, val_mul_inv, one_mul]

/-- Pull a velocity matrix back by scaling both inner position coordinates. -/
@[expose] def pullVelocity (w : Fˣ) (V : GapPair.V) : GapPair.V :=
  Matrix.of fun i j => V (shoreScale w i) (shoreScale w j)

/-- Divide the phase offset at every block by w. -/
@[expose] def scaledPhase (w : Fˣ) (D : PhaseTable) : PhaseTable :=
  fun a => ((w⁻¹ : Fˣ) : F) * D a

/-- Evaluate the normal form at the embedding with exponent multiplier 1/w. -/
@[expose] def clockBoard (w : Fˣ) (P : Rays) (D : PhaseTable) : Square :=
  fun i j => tone (((w⁻¹ : Fˣ) : F) * letter P D i j)

theorem original_entry_pull (w : Fˣ) (P : Rays) (D : PhaseTable) (i j : Axis) :
    clockBoard w P D (shoreScale w i) (shoreScale w j) =
      Projected.General.H P (scaledPhase w D) i j := by
  change tone (((w⁻¹ : Fˣ) : F) * letter P D (shoreScale w i) (shoreScale w j)) =
    tone (letter P (scaledPhase w D) i j)
  apply congrArg tone
  rw [digit_at, digit_at]
  change ((w⁻¹ : Fˣ) : F) *
    (((w : F) * i.2) * j.1 + D (i.1,j.1) + ((w : F) * j.2) * P j.1 i.1) =
      i.2 * j.1 + ((w⁻¹ : Fˣ) : F) * D (i.1,j.1) + j.2 * P j.1 i.1
  rw [mul_add, mul_add, ← mul_assoc _ ((w : F) * i.2) j.1,
    ← mul_assoc _ (w : F) i.2, ← mul_assoc _ ((w : F) * j.2) (P j.1 i.1),
    ← mul_assoc _ (w : F) j.2, val_inv_mul, one_mul, one_mul]

theorem physical_pull (w : Fˣ) (P : Rays) (D : PhaseTable) (V : GapPair.V) :
    pullVelocity w (actOn (clockBoard w P D) V) =
      actOn (Projected.General.H P (scaledPhase w D)) (pullVelocity w V) := by
  ext i j
  let R := shoreScale w
  let H₀ := clockBoard w P D
  let H₁ := Projected.General.H P (scaledPhase w D)
  change (∑ l, ∑ m, rectangle H₀ (R i) (R j) l m * V l m) =
    ∑ l, ∑ m, rectangle H₁ i j l m * V (R l) (R m)
  rw [← Equiv.sum_comp R (fun l => ∑ m, rectangle H₀ (R i) (R j) l m * V l m)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Equiv.sum_comp R (fun m => rectangle H₀ (R i) (R j) (R l) m * V (R l) m)]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold rectangle
  simp only [H₀, H₁, R, original_entry_pull]

theorem frequency_pull (w : Fˣ) (V : GapPair.V) (a p : Axis) :
    pack (pullVelocity w V) a (freqScale w p) = pack V a p := by
  rw [pack_at, pack_at]
  unfold analyse
  apply congrArg (fun z : ℂ => z * (25 : ℂ)⁻¹)
  let f := fun z : Axis => tone (-(dot p z)) * V (a.1,z.1) (a.2,z.2)
  change (∑ z : Axis, tone (-(dot (freqScale w p) z)) *
    V (a.1,(w : F)*z.1) (a.2,(w : F)*z.2)) = ∑ z, f z
  rw [← Equiv.sum_comp (freqScale w) f]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e : dot (freqScale w p) z = dot p (freqScale w z) := by
    change ((w : F)*p.1)*z.1 + ((w : F)*p.2)*z.2 =
      p.1*((w : F)*z.1) + p.2*((w : F)*z.2)
    ring
  rw [e]; rfl

theorem physical_angular_read (w : Fˣ) (P : Rays) (D : PhaseTable)
    (V : GapPair.V) (i j : Axis) :
    (GapData.angular (letter P D) w⁻¹ *ᵥ (fun z => V z.1 z.2)) (i,j) =
      actOn (clockBoard w P D) V i j := by
  let A := letter P D
  let u := ((w⁻¹ : Fˣ) : F)
  have cell (l m : Axis) :
      GapData.angular A w⁻¹ (i,j) (l,m) =
        rectangle (clockBoard w P D) i j l m := by
    change (25 : ℂ)⁻¹ * tone (u * (A i m + A l j - A i j - A l m)) =
      tone (u*A i m) * tone (u*A l j) *
        conj (tone (u*A i j) * tone (u*A l m)) / 25
    have e : u * (A i m + A l j - A i j - A l m) =
        (u*A i m + u*A l j) - (u*A i j + u*A l m) := by ring
    rw [e, Lines.tone_sub, Lines.tone_add, Lines.tone_add, div_eq_mul_inv]
    exact mul_comm _ _
  change (∑ z : Axis × Axis, GapData.angular A w⁻¹ (i,j) z * V z.1 z.2) =
    ∑ l, ∑ m, rectangle (clockBoard w P D) i j l m * V l m
  rw [Fintype.sum_prod_type]
  simp only [cell]

/-- The paper's unnormalized Fourier expression uses frequency (x,-d). -/
@[expose] def printedFourier (V : GapPair.V) (s d k x : F) : ℂ :=
  (25 : ℂ) * pack V (s,k) (x,-d)

theorem printed_fourier_read (V : GapPair.V) (s d k x : F) :
    printedFourier V s d k x =
      ∑ a : Axis, tone (d*a.2 - a.1*x) * V (s,a.1) (k,a.2) := by
  unfold printedFourier
  rw [pack_at]
  unfold analyse
  have cancel (z : ℂ) : (25 : ℂ) * (z * (25 : ℂ)⁻¹) = z := by
    rw [mul_left_comm]
    norm_num
  rw [cancel]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg (fun z : F => tone z * V (s,a.1) (k,a.2)) (by unfold dot; ring)

theorem printed_weighted_action (w : Fˣ) (P : Rays) (D : PhaseTable)
    (V : GapPair.V) (s d k x : F) :
    let j := k + (w : F)*x
    let r := (P k).symm (P k s - (w : F)*d)
    let d' := ((w⁻¹ : Fˣ) : F) * (P j s - P j r)
    printedFourier (actOn (clockBoard w P D) V) s d k x =
      tone (((w⁻¹ : Fˣ) : F) * (D (s,j)-D (r,j)+D (r,k)-D (s,k))) *
        printedFourier V r d' j x := by
  let j := k + (w : F)*x
  let r := (P k).symm (P k s - (w : F)*d)
  let d' := ((w⁻¹ : Fˣ) : F) * (P j s - P j r)
  let a : Axis := (s,k)
  let c : Axis := (r,j)
  let p : Axis := (x,-d)
  let q : Axis := (x,-d')
  have hs : startRay P a c = freqScale w p := by
    apply Prod.ext
    · change k + (w : F)*x - k = (w : F)*x
      ring
    · change P k ((P k).symm (P k s - (w : F)*d)) - P k s = (w : F)*(-d)
      rw [Equiv.apply_symm_apply]
      ring
  have he : endRay P a c = freqScale w q := by
    apply Prod.ext
    · change k + (w : F)*x - k = (w : F)*x
      ring
    · change P j r - P j s =
        (w : F)*(-(((w⁻¹ : Fˣ) : F) * (P j s - P j r)))
      rw [mul_neg, ← mul_assoc, val_mul_inv, one_mul]
      ring
  have ht : -(toll (scaledPhase w D) a c) =
      ((w⁻¹ : Fˣ) : F) * (D (s,j)-D (r,j)+D (r,k)-D (s,k)) := by
    change -((((w⁻¹ : Fˣ) : F)*D (r,j) - ((w⁻¹ : Fˣ) : F)*D (s,j)) -
      (((w⁻¹ : Fˣ) : F)*D (r,k) - ((w⁻¹ : Fˣ) : F)*D (s,k))) = _
    ring
  let V' := pullVelocity w V
  have ord := Projected.General.ordered P (scaledPhase w D) (pack V')
  rw [unpack_pack] at ord
  have main :
      pack (actOn (clockBoard w P D) V) a p =
        tone (-(toll (scaledPhase w D) a c)) * pack V c q := by
    rw [← frequency_pull w (actOn (clockBoard w P D) V) a p, physical_pull,
      show pullVelocity w V = V' from rfl, ord, pack_unpack, ← hs,
      Projected.General.step_on_ray, he, frequency_pull]
  change (25 : ℂ) * pack (actOn (clockBoard w P D) V) a p =
    tone (((w⁻¹ : Fˣ) : F) * (D (s,j)-D (r,j)+D (r,k)-D (s,k))) *
      ((25 : ℂ) * pack V c q)
  rw [main, ht]
  ring

/-- Direct pointwise weighted-permutation identity for the original angular
matrix at the printed embedding, not just a characteristic polynomial. -/
theorem printed_angular_action (w : Fˣ) (P : Rays) (D : PhaseTable)
    (V : GapPair.V) (s d k x : F) :
    let j := k + (w : F)*x
    let r := (P k).symm (P k s - (w : F)*d)
    let d' := ((w⁻¹ : Fˣ) : F) * (P j s - P j r)
    let Y : GapPair.V := Matrix.of fun i j =>
      (GapData.angular (letter P D) w⁻¹ *ᵥ (fun z => V z.1 z.2)) (i,j)
    printedFourier Y s d k x =
      tone (((w⁻¹ : Fˣ) : F) * (D (s,j)-D (r,j)+D (r,k)-D (s,k))) *
        printedFourier V r d' j x := by
  have Yeq : (Matrix.of fun i j =>
      (GapData.angular (letter P D) w⁻¹ *ᵥ (fun z => V z.1 z.2)) (i,j)) =
      actOn (clockBoard w P D) V :=
    Matrix.ext (physical_angular_read w P D V)
  dsimp only
  rw [Yeq]
  exact printed_weighted_action w P D V s d k x

end LegendrePairs.Order25.FifthCensus.GapPair.WeightedClock
end
