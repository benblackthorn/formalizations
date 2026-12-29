module

public import RFT21KoszulFreshInterface
public import Mathlib.Algebra.Polynomial.Eval.Defs

public section

/- Replace a single fresh variable by the indeterminate over the
   quotient by the prior cuts. This is not a field-valued argument. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Koszul
open scoped Classical

variable {K σ : Type} [Field K] {Q : Type} [CommRing Q] [Algebra K Q]

/-- Constant polynomial embedding as an algebra map. -/
@[expose] def constant (K Q : Type) [Field K] [CommRing Q] [Algebra K Q] :
    Q →ₐ[K] Polynomial Q where
  toRingHom := Polynomial.C
  commutes' _ := rfl

theorem change_coeff (p : Polynomial K) :
    Polynomial.aeval (Polynomial.X : Polynomial Q) p =
    p.map (algebraMap K Q) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C,Polynomial.map_C]; rfl
  | add p q hp hq => rw [map_add,Polynomial.map_add,hp,hq]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,Polynomial.map_mul,ih,
      Polynomial.aeval_X,Polynomial.map_X]

/-- Substitution leaving one variable free and evaluating the others as constants. -/
@[expose] def freeAt (q : MvPolynomial σ K →ₐ[K] Q) (i : σ) :
    MvPolynomial σ K →ₐ[K] Polynomial Q :=
  MvPolynomial.aeval (fun j => if j = i then Polynomial.X else Polynomial.C (q (MvPolynomial.X j)))

theorem free_X (q : MvPolynomial σ K →ₐ[K] Q) (i j : σ) :
    freeAt q i (MvPolynomial.X j) =
      if j = i then Polynomial.X else Polynomial.C (q (MvPolynomial.X j)) := by
  unfold freeAt
  rw [MvPolynomial.aeval_X]

theorem free_univariate (q : MvPolynomial σ K →ₐ[K] Q) (i : σ)
    (p : Polynomial K) :
    freeAt q i (univariate i p) = p.map (algebraMap K Q) := by
  rw [univariate_apply,free_X,ite_eq_left rfl,change_coeff]

theorem free_kills {J : Ideal (MvPolynomial σ K)} {i : σ} (h : Fresh J i)
    (q : MvPolynomial σ K →ₐ[K] Q) (hq : ∀ p ∈ J, q p = 0) :
    ∀ p ∈ J, freeAt q i p = 0 := by
  apply h ((constant K Q).comp q) (freeAt q i)
  · intro j ne
    rw [free_X,ite_eq_right ne]; rfl
  · intro p hp
    change constant K Q (q p) = 0
    rw [hq p hp,map_zero]

theorem put_back (q : MvPolynomial σ K →ₐ[K] Q) (i : σ)
    (u : MvPolynomial σ K) :
    Polynomial.aeval (q (MvPolynomial.X i)) (freeAt q i u) = q u := by
  let a : Polynomial Q →ₐ[Q] Q := Polynomial.aeval (q (MvPolynomial.X i))
  have hv (j : σ) : a (freeAt q i (MvPolynomial.X j)) = q (MvPolynomial.X j) := by
    rw [free_X]
    by_cases e : j = i
    · rw [ite_eq_left e,e]; simp only [a,Polynomial.aeval_X]
    · rw [ite_eq_right e]; simp only [a,Polynomial.aeval_C]; rfl
  change a (freeAt q i u) = q u
  induction u using MvPolynomial.induction_on with
  | C c =>
    change a (freeAt q i (algebraMap K (MvPolynomial σ K) c)) =
      q (algebraMap K (MvPolynomial σ K) c)
    rw [(freeAt q i).commutes,q.commutes]
    change a (Polynomial.C (algebraMap K Q c)) = _
    simp only [a,Polynomial.aeval_C]; rfl
  | add u v hu hv' => simp only [map_add,hu,hv']
  | mul_X u j hu => simp only [map_mul,hu,hv]

end Koszul
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
