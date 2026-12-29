module

public import Cyc22DigitsLabelCentralFlatQuadSevenIntegral
public import Cyc22ZeroRepeatSkewCyclicSpecialization
public import Cyc22ZeroRepeatSkewScalarCertificates
public import Mathlib.RingTheory.Polynomial.Vieta

public section

open
  Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.QuadJets.Seven.Low
    renaming atom → monomial

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming CoeffRow → Cyclic11

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.SkewPositive

open Polynomial
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
  (phase phase_add phase_zero)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  (skewCChart skewNChart)
open scoped BigOperators

/-- Elementary symmetric term in the exact group ring: a product of selected
site phases is the single monomial with their actual exponent sum. -/
def elementary (S : Finset K) (d : ℕ) : Cyclic11 :=
  fun k => ∑ T ∈ S.powersetCard d, monomial (∑ x ∈ T, x) k

/-- Six cyclic coefficient rows with reciprocal middle pairs and unit ends. -/
def cSignature (t : Fin 3) : Fin 6 → Cyclic11 :=
  let S := signature t
  ![monomial 0,S.M,S.P,star S.P,star S.M,monomial 0]

/-- Four cyclic coefficient rows assembled from the short signature data. -/
def nSignature (t : Fin 3) : Fin 4 → Cyclic11 :=
  let S := signature t
  ![monomial 0,S.J,times S.Kc (star S.J),S.Kc]

private theorem ordered_C_signature (t : Fin 3) (j : Fin 6) (e : K) :
    elementary (skewCChart t) j.val e = cSignature t j e := by
  fin_cases t <;> fin_cases j <;> revert e <;> decide

private theorem ordered_N_signature (t : Fin 3) (j : Fin 4) (e : K) :
    elementary (skewNChart t) j.val e = nSignature t j e := by
  fin_cases t <;> fin_cases j <;> revert e <;> decide

/-- The product of the selected physical phase entries is the exact signed
column exponent sum and uses one q throughout. -/
theorem phase_finset_product (q : C22ProjectiveRoot) (u : K) (S : Finset K) :
    (∏ x ∈ S, phase q (u*x)) = phase q (u*∑ x ∈ S, x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert x S h ih =>
    rw [Finset.prod_insert h,Finset.sum_insert h,ih,mul_add,phase_add]

theorem evaluate_elementary (q : C22ProjectiveRoot) (u : K) (S : Finset K) (d : ℕ) :
    evaluate q u (elementary S d) =
      ∑ T ∈ S.powersetCard d, ∏ x ∈ T, phase q (u*x) := by
  classical
  simp only [evaluate,elementary,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  rw [phase_finset_product]
  exact eval_monomial q u _

private theorem poly_elementary (q : C22ProjectiveRoot) (u : K) (S : Finset K) :
    (∏ x ∈ S, (X-C (phase q (u*x)))) =
      ∑ j ∈ Finset.range (S.card+1),
        (-1 : ℂ[X])^j * (C (evaluate q u (elementary S j)) * X^(S.card-j)) := by
  classical
  let f : K → ℂ := fun x => phase q (u*x)
  have h := Multiset.prod_X_sub_X_eq_sum_esymm (S.val.map f)
  simpa only [Multiset.map_map,Multiset.card_map,Finset.card,Finset.prod,
    Finset.esymm_map_val,evaluate_elementary,Function.comp_def,f] using h

/-- The literal degree-five C polynomial at the same phase q. -/
@[expose] noncomputable def physicalQC (q : C22ProjectiveRoot) (u : K) (t : Fin 3) : ℂ[X] :=
  let S := signature t
  X^5-C (evaluate q u S.M)*X^4+C (evaluate q u S.P)*X^3-
    C (evaluate q u (star S.P))*X^2+C (evaluate q u (star S.M))*X-1

/-- The literal degree-three N polynomial at the same phase q. -/
@[expose] noncomputable def physicalQN (q : C22ProjectiveRoot) (u : K) (t : Fin 3) : ℂ[X] :=
  let S := signature t
  X^3-C (evaluate q u S.J)*X^2+C (evaluate q u (times S.Kc (star S.J)))*X-
    C (evaluate q u S.Kc)

theorem physical_C_factorization (q : C22ProjectiveRoot) (u : K) (t : Fin 3) :
    physicalQC q u t = ∏ x ∈ skewCChart t, (X-C (phase q (u*x))) := by
  have size : (skewCChart t).card = 5 := by fin_cases t <;> decide
  have read (k : Fin 6) : elementary (skewCChart t) k.val = cSignature t k :=
    funext (ordered_C_signature t k)
  rw [poly_elementary,size]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  erw [read 0,read 1,read 2,read 3,read 4,read 5]
  simp [physicalQC,cSignature,eval_monomial,phase_zero]; ring

theorem physical_N_factorization (q : C22ProjectiveRoot) (u : K) (t : Fin 3) :
    physicalQN q u t = ∏ x ∈ skewNChart t, (X-C (phase q (u*x))) := by
  have size : (skewNChart t).card = 3 := by fin_cases t <;> decide
  have read (k : Fin 4) : elementary (skewNChart t) k.val = nSignature t k :=
    funext (ordered_N_signature t k)
  rw [poly_elementary,size]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  erw [read 0,read 1,read 2,read 3]
  simp [physicalQN,nSignature,eval_monomial,phase_zero]; ring

theorem physical_C_at_node (q : C22ProjectiveRoot) (u : K) (t : Fin 3)
    {x : K} (hx : x ∈ skewCChart t) : (physicalQC q u t).eval (phase q (u*x)) = 0 := by
  rw [physical_C_factorization]
  change evalRingHom (phase q (u*x)) (∏ a ∈ skewCChart t, (X-C (phase q (u*a)))) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero hx (by simp [evalRingHom])

theorem physical_N_at_node (q : C22ProjectiveRoot) (u : K) (t : Fin 3)
    {x : K} (hx : x ∈ skewNChart t) : (physicalQN q u t).eval (phase q (u*x)) = 0 := by
  rw [physical_N_factorization]
  change evalRingHom (phase q (u*x)) (∏ a ∈ skewNChart t, (X-C (phase q (u*a)))) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero hx (by simp [evalRingHom])

end RF.CyclicRootRoles.At22.SkewPositive
