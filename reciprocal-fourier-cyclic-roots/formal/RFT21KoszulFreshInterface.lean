module

public import RFT21KoszulRegularInterface
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

public section

/- Prior cuts not involving the current variable are stable under
   changing that variable, with values in any commutative algebra. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Koszul
open scoped Classical

variable {K σ : Type} [Field K] {n : ℕ}
variable {J : Ideal (MvPolynomial σ K)} {i j : σ}

/-- Changing just this variable preserves assignments that annihilate the ideal. -/
@[expose] def Fresh (J : Ideal (MvPolynomial σ K)) (i : σ) : Prop :=
  ∀ {B : Type} [CommRing B] [Algebra K B] (f g : MvPolynomial σ K →ₐ[K] B),
    (∀ j, j ≠ i → f (MvPolynomial.X j) = g (MvPolynomial.X j)) →
    (∀ p ∈ J, f p = 0) → ∀ p ∈ J, g p = 0

theorem fresh_empty (i : σ) : Fresh (⊥ : Ideal (MvPolynomial σ K)) i := by
  intro B _ _ f g h van p hp
  have hp' : p = 0 := by simpa using hp
  rw [hp',map_zero]

/-- Substitution of one multivariate variable into a univariate polynomial. -/
@[expose] def univariate (j : σ) (p : Polynomial K) : MvPolynomial σ K :=
  Polynomial.aeval (MvPolynomial.X j : MvPolynomial σ K) p

theorem univariate_apply {B : Type} [CommRing B] [Algebra K B]
    (f : MvPolynomial σ K →ₐ[K] B) (j : σ) (p : Polynomial K) :
    f (univariate j p) = Polynomial.aeval (f (MvPolynomial.X j)) p :=
  (Polynomial.aeval_algHom_apply f (MvPolynomial.X j) p).symm

theorem Fresh.enlarge_other (h : Fresh J i) (ne : j ≠ i) (p : Polynomial K) :
    Fresh (enlarge J (univariate j p)) i := by
  intro B _ _ f g agree van y hy
  let r : MvPolynomial σ K := univariate j p
  have vanJ : ∀ t ∈ J, g t = 0 := by
    apply h f g agree
    intro t ht
    apply van
    refine ⟨0,?_⟩
    rwa [mul_zero,sub_zero]
  have kill : f r = 0 := by
    apply van
    refine ⟨1,?_⟩
    change r-r*1 ∈ J
    rw [mul_one,sub_self]
    exact J.zero_mem
  have kill' : g r = 0 := by
    unfold r at kill ⊢
    rw [univariate_apply,agree j ne] at kill
    rw [univariate_apply]
    exact kill
  obtain ⟨u,hu⟩ := hy
  have eq := vanJ (y-r*u) hu
  rwa [map_sub,map_mul,kill',zero_mul,sub_zero] at eq

theorem monic_in_rows (f : Fin n → MvPolynomial σ K)
    (hf : Module.Finite K (MvPolynomial σ K ⧸ generators f)) (i : σ) :
    ∃ p : Polynomial K, p.Monic ∧ univariate i p ∈ generators f := by
  let : Module.Finite K (MvPolynomial σ K ⧸ generators f) := hf
  let q := Ideal.Quotient.mkₐ K (generators f)
  have h : IsIntegral K (q (MvPolynomial.X i)) := by
    apply isIntegral_of_noetherian
    infer_instance
  obtain ⟨p,mon,root⟩ := h
  refine ⟨p,mon,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change q (univariate i p) = 0
  rw [univariate_apply]
  exact root

end Koszul
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
