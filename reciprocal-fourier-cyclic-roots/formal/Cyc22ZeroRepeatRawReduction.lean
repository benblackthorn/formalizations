module

public import Cyc22TinyPicks
public import Cyc22ZeroRepeatIntegralCorrectionRemainder
public import Cyc22ZeroRepeatPhysicalMainLaplace

public section

open Cyc22Tiny11.Picks renaming residue → physicalKey

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Matrix Polynomial
open scoped BigOperators

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

@[simp] theorem physicalKey_val (a : Fin 11) : (physicalKey a).val = a.val :=
  ZMod.val_natCast_of_lt a.isLt

/-- Lift the small inverse factorials by their least nonnegative residues.
Only the reduction matters and the integral constant term is exactly one. -/
noncomputable def integralExpLift : ℤ[X] :=
  ∑ k ∈ Finset.range 9, C ((((k.factorial : F)⁻¹).val : ℕ) : ℤ) * X^k

theorem integralExpLift_at_zero : integralExpLift.eval 0 = 1 := by
  change evalRingHom (0 : ℤ) integralExpLift = 1
  rw [integralExpLift, map_sum]
  rw [Finset.sum_eq_single 0]
  · rw [pow_zero, mul_one, coe_evalRingHom, eval_C]
    rw [Nat.factorial_zero, Nat.cast_one]
    rw [show (1 : F)⁻¹ = 1 by decide +kernel, ZMod.val_one, Nat.cast_one]
  · intro k _ hk
    simp [evalRingHom, zero_pow hk]
  · intro hc
    exact (hc (by decide)).elim

/-- Coefficientwise reduction of integer polynomials modulo eleven. -/
@[expose] noncomputable def reduce11 : ℤ[X] →+* F[X] :=
  mapRingHom (Int.castRingHom F)

private theorem reduce11_X : reduce11 X = X := by simp [reduce11]

theorem integralExpLift_reduce : reduce11 integralExpLift = expPoly8 1 := by
  rw [integralExpLift, map_sum]
  unfold expPoly8
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, map_pow, reduce11_X, one_pow, one_mul]
  congr 1
  change Polynomial.map (Int.castRingHom F)
    (C ((↑((k.factorial : F)⁻¹).val) : ℤ)) = _
  rw [Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem short_column_apply (z : Fin 5 → Fin 11) (N : Fin 3 → Fin 11)
    (n_inj : Function.Injective N) (y : Fin 11) (i : Fin 5) :
    reduce11 (∑ v ∈ Finset.univ.image N,
      2*integralExpLift^(100-y.val*v.val)*integralExpLift^((z i).val*v.val)) =
    physicalShortColumnAfter (physicalKey ∘ z) (physicalKey ∘ N) (physicalKey y) i := by
  classical
  rw [map_sum, Finset.sum_image n_inj.injOn, Fin.sum_univ_three]
  simp only [map_mul, map_pow,
    map_ofNat, integralExpLift_reduce, physicalShortColumnAfter, physicalShortWeight,
    physicalColumnAfter, Function.comp_apply, physicalKey_val, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]

/-- Literal raw-to-F11 main entry equality. N is the ordered listing of the
same three native keys; its image, not another set of equal size, is used. -/
theorem integralMain_reduce_after
    (z : Fin 5 → Fin 11) (H N : Fin 3 → Fin 11) (hn : Function.Injective N)
    (y₁ y₂ : Fin 11) :
    (actualFiveMainColumns integralExpLift z H (Finset.univ.image N) y₁ y₂).map reduce11 =
      physicalMainMatrixAfter (physicalKey ∘ z) (physicalKey ∘ H) (physicalKey ∘ N)
        (physicalKey y₁) (physicalKey y₂) := by
  classical
  apply Matrix.ext
  intro i j
  fin_cases j
  · change reduce11 (integralExpLift^((z i).val*(H 0).val)) =
      (expPoly8 1)^((physicalKey (z i)).val*(physicalKey (H 0)).val)
    rw [map_pow, integralExpLift_reduce, physicalKey_val, physicalKey_val]
  · change reduce11 (integralExpLift^((z i).val*(H 1).val)) =
      (expPoly8 1)^((physicalKey (z i)).val*(physicalKey (H 1)).val)
    rw [map_pow, integralExpLift_reduce, physicalKey_val, physicalKey_val]
  · change reduce11 (integralExpLift^((z i).val*(H 2).val)) =
      (expPoly8 1)^((physicalKey (z i)).val*(physicalKey (H 2)).val)
    rw [map_pow, integralExpLift_reduce, physicalKey_val, physicalKey_val]
  · exact short_column_apply z N hn y₁ i
  · exact short_column_apply z N hn y₂ i

/-- The exact integer corrected determinant, reduced and composed, agrees with
the original three E8 pairs modulo X^16. This invokes the actual integral
correction, not an assumed determinant zero or unrelated Laurent representative. -/
theorem correctedFive_reduce_comp_X16
    (z : Fin 5 → Fin 11) (hz : Function.Injective z)
    (H N : Fin 3 → Fin 11) (hn : Function.Injective N) (y₁ y₂ : Fin 11) :
    X^16 ∣
      (reduce11 (integralCorrectedFive z H (Finset.univ.image N) y₁ y₂).det).comp (expPoly8 1) -
      expPairedMainAfter (physicalKey ∘ z) (physicalKey ∘ H) (physicalKey ∘ N)
        (physicalKey y₁) (physicalKey y₂) := by
  obtain ⟨E, hE⟩ :=
    integralCorrectedFive_det_comp integralExpLift integralExpLift_at_zero z hz
      H (Finset.univ.image N) y₁ y₂
  have hmap := congrArg reduce11 hE
  simp only [map_add, map_mul, map_pow, reduce11_X, RingHom.map_det] at hmap
  have main := integralMain_reduce_after z H N hn y₁ y₂
  change reduce11.mapMatrix (actualFiveMainColumns integralExpLift z H
    (Finset.univ.image N) y₁ y₂) = _ at main
  rw [main] at hmap
  have compat (p : ℤ[X]) :
      reduce11 (p.comp integralExpLift) = (reduce11 p).comp (expPoly8 1) := by
    change (p.comp integralExpLift).map (Int.castRingHom F) = _
    rw [Polynomial.map_comp]
    exact congrArg (fun T => (reduce11 p).comp T) integralExpLift_reduce
  rw [← compat, hmap]
  obtain ⟨Q,hQ⟩ := physicalMain_X16 (physicalKey ∘ z) (physicalKey ∘ H)
    (physicalKey ∘ N) (physicalKey y₁) (physicalKey y₂)
  refine ⟨Q + reduce11 E, ?_⟩
  calc
    _ = ((physicalMainMatrixAfter (physicalKey ∘ z) (physicalKey ∘ H)
             (physicalKey ∘ N) (physicalKey y₁) (physicalKey y₂)).det -
           expPairedMainAfter (physicalKey ∘ z) (physicalKey ∘ H) (physicalKey ∘ N)
             (physicalKey y₁) (physicalKey y₂)) + X^16 * reduce11 E := by ring
    _ = _ := by rw [hQ]; ring

end RF.CyclicRootRoles.At22.ZeroRepeat
