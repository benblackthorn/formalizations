module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import RFProtected_Legendre_Kary_Signed_FourierNewtonChoose

public section

/-! Every square minor of a prime-order Fourier matrix over a
characteristic-zero field containing the chosen primitive root is nonzero. -/

namespace Legendre.Kary.Signed.Laurent.FourierNewton

open Polynomial

private theorem reduction_one_zero {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    {z : K} (hz : IsPrimitiveRoot z p) (P : ℤ[X])
    (h : P.eval₂ (Int.castRingHom K) z=0) :
    P.eval₂ (Int.castRingHom (ZMod p)) 1=0 := by
  have h' : aeval z P=0 := by simpa only [aeval_def,algebraMap_int_eq] using h
  have D := minpoly.isIntegrallyClosed_dvd
    (hz.isIntegral (Fact.out : Nat.Prime p).pos : IsIntegral ℤ z) h'
  rw [←cyclotomic_eq_minpoly hz (Fact.out : Nat.Prime p).pos] at D
  obtain ⟨Q,e⟩ := D
  have C0 : (cyclotomic p ℤ).eval₂ (Int.castRingHom (ZMod p)) 1=0 := by
    rw [eval₂_eq_eval_map,map_cyclotomic_int,eval_one_cyclotomic_prime,ZMod.natCast_self]
  rw [e,eval₂_mul,C0,zero_mul]

theorem prime_fourier_minor {p r : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    {z : K} (hz : IsPrimitiveRoot z p) (a b : Fin r→ZMod p)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    (Matrix.of (fun i j : Fin r => z^((a i).val*(b j).val))).det≠0 := by
  classical
  let aExt (i : ℕ) : ℕ := if h : i<r then (a ⟨i,h⟩).val else 0
  let w (i : ℕ) : ℤ[X] := X^(aExt i)
  let P (j : Fin r) : (ℤ[X])[X] := X^(b j).val
  let Q := newtonMatrix P w
  let ev : ℤ[X]→+*K := eval₂RingHom (Int.castRingHom K) z
  let red : ℤ[X]→+*ZMod p := eval₂RingHom (Int.castRingHom (ZMod p)) 1
  have redW : (red ∘ w)=(fun _=>1) := by
    funext i
    simp [w,red]
  have redQ : Q.map red=Matrix.of (fun (i j : Fin r) => ((b j).val.choose i.val:ZMod p)) := by
    ext i j
    change red (coeff (P j) w i.val)=(b j).val.choose i.val
    rw [map_coeff,redW]
    simpa only [P,Polynomial.map_pow,Polynomial.map_X] using
      (choose_coeff (R:=ZMod p) (b j).val i.val)
  have redD : red Q.det≠0 := by
    rw [RingHom.map_det]
    change (Q.map red).det≠0
    rw [redQ]
    exact choose_matrix_det b hb
  have evD : ev Q.det≠0 := fun h => redD (reduction_one_zero hz Q.det h)
  let T : Matrix (Fin r) (Fin r) K := newtonMatrix (fun j=>X^(b j).val) (ev ∘ w)
  have evQ : Q.map ev=T := by
    ext i j
    change ev (coeff (P j) w i.val)=coeff (X^(b j).val) (ev ∘ w) i.val
    rw [map_coeff]
    simp only [P,Polynomial.map_pow,Polynomial.map_X]
  have Tn : T.det≠0 := by
    rw [RingHom.map_det] at evD
    change (Q.map ev).det≠0 at evD
    rwa [evQ] at evD
  have Xz : ev (X:ℤ[X])=z := by simp [ev]
  have nodes (i : Fin r) : (ev ∘ w) i.val=z^(a i).val := by
    simp only [Function.comp_apply,w,map_pow,Xz,aExt,dite_eq_left i.isLt]
  have nws : Function.Injective (fun i : Fin r => (ev ∘ w) i.val) := by
    intro i j h
    change (ev ∘ w) i.val=(ev ∘ w) j.val at h
    rw [nodes i,nodes j] at h
    apply ha
    exact ZMod.val_injective p (hz.pow_inj (a i).val_lt (a j).val_lt h)
  have N := lower_det_nonzero (r:=r) (ev ∘ w) nws
  have E : (Matrix.of (fun i j : Fin r => z^((a i).val*(b j).val)))=
    lower (ev ∘ w)*T := by
    rw [←evaluation_matrix]
    ext i j
    simp only [Matrix.of_apply,eval_X_pow,nodes,pow_mul]
  rw [E,Matrix.det_mul]
  exact mul_ne_zero N Tn

end Legendre.Kary.Signed.Laurent.FourierNewton
