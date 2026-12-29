module

public import Cyc22ZeroRepeatActualCenteredLongFourth
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Vandermonde

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped BigOperators Classical
open Polynomial Matrix
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

/-- Monic polynomial with a linear factor for each residue in the set. -/
@[expose] noncomputable def keyRootPoly (S : Finset K) : K[X] := ∏ x ∈ S, (X-C x)
/-- Product of the differences from the prescribed roots. -/
@[expose] def keyRootValue (S : Finset K) (v : K) : K := ∏ x ∈ S, (v-x)

theorem keyRootPoly_eval (S : Finset K) (v : K) :
    (keyRootPoly S).eval v = keyRootValue S v := by
  simp [keyRootPoly,keyRootValue,eval_prod]

theorem keyRootValue_ne_zero {S : Finset K} {v : K} (hn : v ∉ S) :
    keyRootValue S v ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro x hx
  exact sub_ne_zero.mpr (fun e => hn (e.symm ▸ hx))

private theorem all_key_polynomial : keyRootPoly Finset.univ = (X^11-X : K[X]) := by
  have roots : (X^11-X : K[X]).roots = (Finset.univ : Finset K).val := by
    simpa only [ZMod.card] using FiniteField.roots_X_pow_card_sub_X K
  have deg : (X^11-X : K[X]).natDegree = 11 :=
    Polynomial.natDegree_X_pow_sub_X (by decide)
  have split : (X^11-X : K[X]).Splits :=
    Polynomial.splits_iff_card_roots.mpr (by rw [roots,deg]; simp [ZMod.card])
  have monic : (X^11-X : K[X]).Monic := by
    apply Polynomial.monic_X_pow_sub
    simp
  symm
  rw [split.eq_prod_roots_of_monic monic,roots]
  rfl

/-- The three literal key sets partition all eleven original field keys. -/
theorem key_polynomial_partition (C N : Finset K) (sep : Disjoint C N) :
    keyRootPoly C * keyRootPoly N * keyRootPoly (C∪N)ᶜ = (X^11-X : K[X]) := by
  rw [← all_key_polynomial,← Finset.union_compl (C∪N)]
  unfold keyRootPoly
  rw [Finset.prod_union disjoint_compl_right,Finset.prod_union sep]

/-- The derivative at the omitted physical N key is evaluated with exactly
that root erased. This is the source of the signed −1 in the common factor. -/
theorem key_derivative_at_omission (C N : Finset K) (sep : Disjoint C N)
    (l : K) (hl : l ∈ N) :
    keyRootValue C l * ((keyRootPoly N).derivative.eval l) * keyRootValue (C∪N)ᶜ l = -1 ∧
    (keyRootPoly N).derivative.eval l = keyRootValue (N.erase l) l := by
  have factor : keyRootPoly N = keyRootPoly (N.erase l)*(X-Polynomial.C l) := by
    unfold keyRootPoly
    exact (Finset.prod_erase_mul _ _ hl).symm
  have dN : (keyRootPoly N).derivative.eval l = keyRootValue (N.erase l) l := by
    rw [factor,derivative_mul]
    simp [keyRootPoly_eval]
  have factored :
      (keyRootPoly C * keyRootPoly (N.erase l) * keyRootPoly (C∪N)ᶜ) * (X-Polynomial.C l) =
        (X^11-X : K[X]) := by
    rw [← key_polynomial_partition C N sep,factor]
    ring
  have e := congrArg (fun p : K[X] => p.derivative.eval l) factored
  have eleven : (11 : K) = 0 := by decide
  rw [derivative_mul] at e
  constructor
  · simpa only [eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,mul_zero,
      zero_add,derivative_sub,derivative_X,derivative_C,sub_zero,eval_one,mul_one,
      eval_neg,derivative_X_pow,Nat.cast_ofNat,eleven,C_0,zero_mul,
        keyRootPoly_eval,dN,zero_sub] using e
  · exact dN

/-- Vandermonde of the actual ordered old H slots followed by i,j. -/
theorem appended_vandermonde (H : Finset K) (h : Fin 3 ≃ ↥H) (i j : K) :
    (Matrix.vandermonde (![ (h 0).val,(h 1).val,(h 2).val,i,j] : Fin 5 → K)).det =
      (Matrix.vandermonde (fun k : Fin 3 => (h k).val)).det *
        keyRootValue H i * keyRootValue H j * (j-i) := by
  have evalH (v : K) : keyRootValue H v =
      (v-(h 0).val)*(v-(h 1).val)*(v-(h 2).val) := by
    calc
      _ = ∏ x : ↥H, (v-x.val) := (Finset.prod_coe_sort _ _).symm
      _ = ∏ k : Fin 3, (v-(h k).val) := (h.prod_comp _).symm
      _ = _ := by simp [Fin.prod_univ_succ]; ring
  have f50 : Finset.Ioi (0 : Fin 5) = {1,2,3,4} := by decide
  have f51 : Finset.Ioi (1 : Fin 5) = {2,3,4} := by decide
  have f52 : Finset.Ioi (2 : Fin 5) = {3,4} := by decide
  have f53 : Finset.Ioi (3 : Fin 5) = {4} := by decide
  have f54 : Finset.Ioi (4 : Fin 5) = ∅ := by decide
  have f30 : Finset.Ioi (0 : Fin 3) = {1,2} := by decide
  have f31 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have f32 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  rw [Matrix.det_vandermonde,Matrix.det_vandermonde,evalH,evalH]
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  simp (disch := decide) [f50,f51,f52,f53,f54,f30,f31,f32]
  ring

/-- Use the three actual N keys i,j,l. The two Vandermonde signs from the
short bracket and the appended pair leave the single signed factor here. -/
theorem signed_pair_weight (C N : Finset K) (sep : Disjoint C N)
    (i j l : K) (hi : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hN : N = {i,j,l}) :
    let H := (C∪N)ᶜ
    let K0 := ((j-i)*(l-i)*(l-j))^2 *
      (keyRootValue H i*keyRootValue H j*keyRootValue H l)
    K0 ≠ 0 ∧
      keyRootValue H i*keyRootValue H j*(j-i)^2 =
        -K0*keyRootValue C l/((keyRootPoly N).derivative.eval l) := by
  let H := (C∪N)ᶜ
  let K0 := ((j-i)*(l-i)*(l-j))^2 *
    (keyRootValue H i*keyRootValue H j*keyRootValue H l)
  have inN_i : i ∈ N := by simp [hN]
  have inN_j : j ∈ N := by simp [hN]
  have inN_l : l ∈ N := by simp [hN]
  have non_H (x : K) (hx : x ∈ N) : x ∉ H := by
    intro hh
    exact (Finset.mem_compl.mp hh) (Finset.mem_union.mpr (Or.inr hx))
  have a := keyRootValue_ne_zero (non_H i inN_i)
  have b := keyRootValue_ne_zero (non_H j inN_j)
  have c := keyRootValue_ne_zero (non_H l inN_l)
  have f := sub_ne_zero.mpr hi.symm
  have g := sub_ne_zero.mpr hil.symm
  have k := sub_ne_zero.mpr hjl.symm
  have d : (keyRootPoly N).derivative.eval l = (l-i)*(l-j) := by
    rw [(key_derivative_at_omission C N sep l inN_l).2]
    have e : N.erase l = {i,j} := by
      ext x
      simp only [hN,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨hne,rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hne rfl).elim
      · rintro (rfl | rfl)
        · exact ⟨hil,Or.inl rfl⟩
        · exact ⟨hjl,Or.inr (Or.inl rfl)⟩
    rw [e,keyRootValue,Finset.prod_insert (by simpa using hi),Finset.prod_singleton]
  have d0 : (keyRootPoly N).derivative.eval l ≠ 0 := by rw [d]; exact mul_ne_zero g k
  have sign := (key_derivative_at_omission C N sep l inN_l).1
  change K0 ≠ 0 ∧ keyRootValue H i*keyRootValue H j*(j-i)^2 =
    -K0*keyRootValue C l/(keyRootPoly N).derivative.eval l
  constructor
  · exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero f g) k))
      (mul_ne_zero (mul_ne_zero a b) c)
  · apply (eq_div_iff d0).mpr
    rw [d] at sign ⊢
    unfold K0
    linear_combination (keyRootValue H i*keyRootValue H j*(j-i)^2*((l-i)*(l-j)))*sign

/-- Squared N Vandermonde times the product of the three H values. -/
@[expose] def commonKeyWeight (H : Finset K) (i j l : K) : K :=
  ((j-i)*(l-i)*(l-j))^2 * (keyRootValue H i*keyRootValue H j*keyRootValue H l)

theorem commonKeyWeight_swap_last (H : Finset K) (i j l : K) :
    commonKeyWeight H i l j = commonKeyWeight H i j l := by
  unfold commonKeyWeight
  ring

theorem commonKeyWeight_cycle (H : Finset K) (i j l : K) :
    commonKeyWeight H j l i = commonKeyWeight H i j l := by
  unfold commonKeyWeight
  ring

/-- Exact main leading weight identity with the long determinant and short
factor, on the original i,j column keys. dz is the unchanged row Vandermonde;
b = l-o enters later grades, but not this literal key-weight readback. -/
theorem physical_main_leading_weight (C N : Finset K) (sep : Disjoint C N)
    (h : Fin 3 ≃ ↥((C∪N)ᶜ)) (i j l y dz : K)
    (hi : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hN : N = {i,j,l})
    (hy : y ≠ 0) (hdz : dz ≠ 0) :
    let H := (C∪N)ᶜ
    let dh := (Matrix.vandermonde (fun k : Fin 3 => (h k).val)).det
    let scale := -8*y*dz*dh*(288 : K)⁻¹ * commonKeyWeight H i j l
    let J := (288 : K)⁻¹*dz*
      (Matrix.vandermonde (![ (h 0).val,(h 1).val,(h 2).val,i,j] : Fin 5 → K)).det
    scale ≠ 0 ∧ 4*J*(-2*(y*(i-j))) =
      scale*(keyRootValue C l/((keyRootPoly N).derivative.eval l)) := by
  dsimp only
  have hh : (Matrix.vandermonde (fun k : Fin 3 => (h k).val)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (fun _ _ e => h.injective (Subtype.ext e))
  obtain ⟨hn,hw⟩ := signed_pair_weight C N sep i j l hi hil hjl hN
  change commonKeyWeight (C∪N)ᶜ i j l ≠ 0 at hn
  change _ = -commonKeyWeight (C∪N)ᶜ i j l * keyRootValue C l /
    (keyRootPoly N).derivative.eval l at hw
  constructor
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by decide : (-8 : K) ≠ 0) hy) hdz) hh) (inv_ne_zero (by decide))) hn
  · rw [appended_vandermonde]
    calc
      _ = (8*y*dz*(Matrix.vandermonde (fun k : Fin 3 => (h k).val)).det*(288 : K)⁻¹) *
          (keyRootValue (C∪N)ᶜ i*keyRootValue (C∪N)ᶜ j*(j-i)^2) := by ring
      _ = _ := by rw [hw,div_eq_mul_inv,div_eq_mul_inv]; ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
