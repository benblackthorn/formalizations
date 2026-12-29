module

public import Cyc22ZeroRepeatPositiveIntegralRoot
public import Cyc22ZeroRepeatPhysicalPairedVanishing

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

open Cyc22Tiny11.Picks renaming residue → physicalKey

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ZeroRepeat

open Polynomial
open scoped Classical
open Legendre.Kary.Signed.Laurent.FourierNewton
open AdjFold.Twelve (opp)
open RF.CyclicRootRoles.At22.ZeroRepeat

private theorem physicalKey_integralAddress (x : K) : physicalKey (integralAddress x) = x := by
  apply ZMod.val_injective 11
  rw [physicalKey_val]
  rfl

private theorem physical_ordered_image (N : Finset K) (n : Fin 3 ≃ ↥N) :
    Finset.univ.image (fun j => integralAddress (n j).val) = N.image integralAddress := by
  ext v
  constructor
  · intro hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨(n j).val,(n j).property,rfl⟩
  · intro hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,hj⟩ := n.surjective (⟨x,hx⟩ : ↥N)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg (fun t : ↥N =>
      integralAddress t.val) hj⟩

/-- The same calculation works with any supplied ordering of the minority keys. -/
theorem integral_eval_to_exp_pairs_low_zero
    (q : C22ProjectiveRoot) (Z H Y N : Finset K)
    (z : Fin 5 ≃ ↥Z) (h : Fin 3 ≃ ↥H) (n : Fin 3 ≃ ↥N) (y : Fin 2 ≃ ↥Y)
    (evalZero : aeval (inverseEvaluationRoot q) (orderedIntegralDet Z H Y N z h y) = 0) :
    ∀ d : ℕ, d < 16 →
      (expPairedMainAfter (fun i => (z i).val) (fun j => (h j).val)
        (fun j => (n j).val) (y 0).val (y 1).val).coeff d = 0 := by
  classical
  intro d hd
  let Z' : Fin 5 → Fin 11 := fun i => integralAddress (z i).val
  let H' : Fin 3 → Fin 11 := fun i => integralAddress (h i).val
  let N' : Fin 3 → Fin 11 := fun i => integralAddress (n i).val
  have hz' : Function.Injective Z' := fun _ _ e =>
    z.injective (Subtype.ext ((ZMod.val_injective 11 (congrArg Fin.val e))))
  have hn' : Function.Injective N' := fun _ _ e =>
    n.injective (Subtype.ext ((ZMod.val_injective 11 (congrArg Fin.val e))))
  have zero' : aeval (inverseEvaluationRoot q)
      (integralCorrectedFive Z' H' (Finset.univ.image N')
        (integralAddress (y 0).val) (integralAddress (y 1).val)).det = 0 := by
    rw [show Finset.univ.image N' = N.image integralAddress from physical_ordered_image N n]
    exact evalZero
  simpa only [Z',H',N',Function.comp_def,physicalKey_integralAddress] using
    actual_exp_pairs_low_zero Z' hz' H' N' hn' (integralAddress (y 0).val)
      (integralAddress (y 1).val) (inverseEvaluationRoot_primitive q) zero' hd

/-- The three order-paired determinants use exactly the original same-q
physical keys. Coefficients 11–15 are the five normalized low grades. -/
theorem positive_zero_repeat_exp_pairs_low_zero
    (q : C22ProjectiveRoot) {U V : Shore}
    (pos : (U,V) ∈ positiveSites q 8 8)
    (u6 : majority U = 6) (v5 : majority V = 5) (hz : doubles V = 0) :
    ∃ a beta : Fin 2,
      let X := keys U a
      let Y := keys U (opp a)
      let C := keys V beta
      let N := keys V (opp beta)
      let H := omittedCols C N
      X.card = 6 ∧ Y.card = 2 ∧ C.card = 5 ∧ N.card = 3 ∧
      Disjoint C N ∧ H.card = 3 ∧
      ∃ (z : Fin 5 ≃ ↥(Xᶜ)) (h : Fin 3 ≃ ↥H) (n : Fin 3 ≃ ↥N) (y : Fin 2 ≃ ↥Y),
        ∀ d : ℕ, d < 16 →
          (expPairedMainAfter (fun i => (z i).val) (fun j => (h j).val)
            (fun j => (n j).val) (y 0).val (y 1).val).coeff d = 0 := by
  classical
  obtain ⟨a,beta,hX,hY,hC,hN,sep,hH,z,h,y,evalZero⟩ :=
    positive_zero_repeat_integral_eval_zero q pos u6 v5 hz
  let N := keys V (opp beta)
  let n : Fin 3 ≃ ↥N := (Finset.equivFinOfCardEq hN).symm
  refine ⟨a,beta,hX,hY,hC,hN,sep,hH,z,h,n,y,?_⟩
  exact integral_eval_to_exp_pairs_low_zero q _ _ _ N z h n y evalZero

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ZeroRepeat
