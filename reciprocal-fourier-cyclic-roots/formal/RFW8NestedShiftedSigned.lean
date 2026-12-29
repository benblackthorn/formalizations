module

public import RFW8NestedIntegerGrade
public import RFW8NestedAnalyticBorder
public import RFW8NestedDetCongruence

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section
namespace RF.Central11.W8Nested

open Polynomial
open RF.Central11.CoefficientSaturation (character)
open RF.CyclicRootRoles.At22.OneRepeatCircular (pow_reduce)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
  (w8NestedSine w8NestedMinor w8_nested_minor_literal w8NestedAnalyticSum)

/-- Append a fifth residue to the four column labels. -/
@[expose] def appendKey (c : Fin 4 → K) (v : K) : Fin 5 → K :=
  fun j => Fin.lastCases v c j

/-- Difference of shifted powers at opposite displacements from the centre. -/
@[expose] def shiftedSine (h v : K) : ℤ[X] :=
  (1+X)^(v-h).val-(1+X)^(-(v-h)).val

/-- Character-difference combination of two shifted integer minors. -/
@[expose] def shiftedSigned (p : Fin 5 → K) (c : Fin 4 → K) (h : K) : ℤ[X] :=
  shiftedSine h (-1) *
    shiftedIntegerMinor (fun i => (p i).val) (fun j => (appendKey c (-1) j).val) +
  shiftedSine h 1 *
    shiftedIntegerMinor (fun i => (p i).val) (fun j => (appendKey c 1 j).val)

theorem shifted_sine_eval {w : ℂ} (h v : K) :
    aeval (w-1) (shiftedSine h v) = w8NestedSine w (v-h) := by
  simp only [shiftedSine,map_sub,map_pow,map_add,map_one,aeval_X,
    w8NestedSine,character,show (1 : K).val=1 by decide,pow_one]
  rw [show 1+(w-1)=w by ring]

theorem shifted_minor_eval {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (p : Fin 5 → K) (c : Fin 4 → K) (v : K) :
    aeval (w-1) (shiftedIntegerMinor (fun i => (p i).val)
      (fun j => (appendKey c v j).val)) = w8NestedMinor w p c v := by
  rw [w8_nested_minor_literal]
  unfold shiftedIntegerMinor
  erw [AlgHom.map_det,AlgHom.mapMatrix_apply]
  apply congrArg Matrix.det
  ext i j
  change aeval (w-1) ((1+X : ℤ[X])^((p i).val*(appendKey c v j).val)) =
    character w 1 (p i*appendKey c v j)
  rw [map_pow,map_add,map_one,aeval_X,show 1+(w-1)=w by ring]
  simp only [character,show (1:K).val=1 by decide,pow_one,ZMod.val_mul]
  exact (pow_reduce w hw.pow_eq_one _).symm

/-- Exact same primitive root: actual uncorrected border sum is the
integer polynomial evaluation at w-1. -/
theorem shifted_signed_eval {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (p : Fin 5 → K) (c : Fin 4 → K) (h : K) :
    aeval (w-1) (shiftedSigned p c h) = w8NestedAnalyticSum w h p c := by
  simp only [shiftedSigned,map_add,map_mul,shifted_sine_eval,
    shifted_minor_eval hw,w8NestedAnalyticSum]

private theorem shifted_sine_grade (h v : K) : (X : ℤ[X]) ∣ shiftedSine h v := by
  have d : (X : ℤ[X])^1 ∣ shiftedSine h v := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    have e : k=0 := by omega
    rw [e]
    simp [shiftedSine,coeff_one_add_X_pow]
  simpa only [pow_one] using d

/-- Ordinary integer shifted polynomial has the complete common
factor X^11. This is independent of primitive-root evaluation. -/
theorem shifted_signed_grade (p : Fin 5 → K) (c : Fin 4 → K) (h : K) :
    (X : ℤ[X])^11 ∣ shiftedSigned p c h := by
  unfold shiftedSigned
  apply dvd_add
  · obtain ⟨Q,hQ⟩ := shifted_sine_grade h (-1)
    obtain ⟨R,hR⟩ := shifted_integer_minor_grade
      (fun i => (p i).val) (fun j => (appendKey c (-1) j).val)
    rw [hQ,hR]
    exact ⟨Q*R,by ring⟩
  · obtain ⟨Q,hQ⟩ := shifted_sine_grade h 1
    obtain ⟨R,hR⟩ := shifted_integer_minor_grade
      (fun i => (p i).val) (fun j => (appendKey c 1 j).val)
    rw [hQ,hR]
    exact ⟨Q*R,by ring⟩

/-- The raw integer minor's exact coefficientwise reduction in F11. -/
theorem map_shifted_minor (p c : Fin 5 → K) :
    (shiftedIntegerMinor (fun i => (p i).val) (fun j => (c j).val)).map
      (Int.castRingHom K) = (rawModMatrix p c).det := by
  unfold shiftedIntegerMinor
  change (Polynomial.mapRingHom (Int.castRingHom K)) _ = _
  erw [RingHom.map_det,RingHom.mapMatrix_apply]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  change Polynomial.map (Int.castRingHom K) ((1+X : ℤ[X])^((p i).val*(c j).val)) = _
  simp [rawModMatrix]

end RF.Central11.W8Nested
end
