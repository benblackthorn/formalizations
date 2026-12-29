module

public import RFC2pNewtonBlocks
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.BigOperators.Fin

public section

/-! Division by consecutive monic linear factors gives the Newton
coefficient matrix without any appeal to a generalized determinant. -/

namespace Legendre.Kary.Signed.Laurent.FourierNewton

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The quotient after successively dividing P by the monic factors X − w i for i < n. -/
@[expose] noncomputable def quot (P : R[X]) (w : ℕ→R) : ℕ→R[X]
  | 0 => P
  | n+1 => quot P w n /ₘ (X-C (w n))

/-- Newton coefficient from the successive quotient at the current node. -/
@[expose] noncomputable def coeff (P : R[X]) (w : ℕ→R) (n : ℕ) : R :=
  (quot P w n).eval (w n)

theorem quot_step (P : R[X]) (w : ℕ→R) (n : ℕ) :
    C (coeff P w n)+(X-C (w n))*quot P w (n+1)=quot P w n := by
  change C ((quot P w n).eval (w n)) + (X-C (w n)) *
    ((quot P w n) /ₘ (X-C (w n))) = quot P w n
  rw [←modByMonic_X_sub_C_eq_C_eval]
  exact modByMonic_add_div _ _

theorem map_quot (f : R→+*S) (P : R[X]) (w : ℕ→R) (n : ℕ) :
    (quot P w n).map f=quot (P.map f) (f ∘ w) n := by
  induction n with
  | zero => rfl
  | succ n h =>
    simp only [quot,map_divByMonic f (monic_X_sub_C (w n)),Polynomial.map_sub,map_X,map_C,h,
      Function.comp_apply]

theorem map_coeff (f : R→+*S) (P : R[X]) (w : ℕ→R) (n : ℕ) :
    f (coeff P w n)=coeff (P.map f) (f ∘ w) n := by
  unfold coeff
  rw [←eval_map_apply, map_quot]
  rfl

/-- Value of a Newton basis polynomial on the prescribed node sequence. -/
abbrev basisEval (w : ℕ→R) (x : R) (n : ℕ) : R :=
  Legendre.Kary.Signed.C2pNewton.basis w x n

theorem basis_succ (w : ℕ→R) (x : R) (n : ℕ) :
    basisEval w x (n+1)=basisEval w x n*(x-w n) := by
  exact Legendre.Kary.Signed.C2pNewton.basis_succ w x n

theorem eval_prefix (P : R[X]) (w : ℕ→R) (x : R) (n : ℕ) :
    P.eval x=(∑k∈Finset.range n,basisEval w x k*coeff P w k)+
        basisEval w x n*(quot P w n).eval x := by
  induction n with
  | zero => simp [basisEval,Legendre.Kary.Signed.C2pNewton.basis,quot]
  | succ n h =>
    have A := congrArg (fun F : R[X] => F.eval x) (quot_step P w n)
    simp only [eval_add,eval_sub,eval_mul,eval_X,eval_C] at A
    rw [h,Finset.sum_range_succ,basis_succ,←A]
    ring

theorem basis_diagonal (w : ℕ→R) {m n : ℕ} (h : m<n) :
    basisEval w (w m) n=0 := by
  exact Legendre.Kary.Signed.C2pNewton.basis_zero_above w m n h

theorem eval_at_node {r : ℕ} (P : R[X]) (w : ℕ→R) (i : Fin r) :
    P.eval (w i) = ∑ k : Fin r,basisEval w (w i) k*coeff P w k := by
  rw [eval_prefix P w (w i) r,basis_diagonal w i.isLt,zero_mul,add_zero,
    Finset.sum_range]

/-- Lower triangular Newton evaluation matrix on the first nodes. -/
abbrev lower {r : ℕ} (w : ℕ→R) : Matrix (Fin r) (Fin r) R :=
  Legendre.Kary.Signed.C2pNewton.triangle r w

/-- Matrix of Newton coefficients of a polynomial family. -/
@[expose] noncomputable def newtonMatrix {r : ℕ} (P : Fin r→R[X]) (w : ℕ→R) :
    Matrix (Fin r) (Fin r) R := Matrix.of fun k j => coeff (P j) w k

theorem evaluation_matrix {r : ℕ} (P : Fin r→R[X]) (w : ℕ→R) :
    (Matrix.of (fun i j : Fin r => (P j).eval (w i))) = lower w * newtonMatrix P w := by
  ext i j
  exact eval_at_node (P j) w i

theorem lower_det_nonzero [IsDomain R] {r : ℕ} (w : ℕ→R)
    (different : Function.Injective (fun i : Fin r => w i)) : (lower (r:=r) w).det≠0 := by
  exact Legendre.Kary.Signed.C2pNewton.triangle_det_ne_zero r w different

end Legendre.Kary.Signed.Laurent.FourierNewton
