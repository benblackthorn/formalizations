module

public import RFT21KoszulVariableInterface
public import Mathlib.Algebra.Polynomial.Degree.Operations

public section

/- Cancellation over arbitrary intermediate quotient rings. There
   is no nontriviality, reducedness or domain hypothesis on Q. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Koszul
open scoped Classical

theorem cancel_monic {Q : Type} [CommRing Q] {p u : Polynomial Q}
    (mon : p.Monic) (hz : p*u = 0) : u = 0 := by
  by_contra ne
  have top : p.leadingCoeff * u.leadingCoeff ≠ 0 := by
    have hp : p.leadingCoeff = 1 := mon
    rw [hp,one_mul]
    exact Polynomial.leadingCoeff_ne_zero.mpr ne
  have he : (p*u).leadingCoeff = p.leadingCoeff * u.leadingCoeff := by
    apply Polynomial.leadingCoeff_mul'
    exact top
  rw [hz,Polynomial.leadingCoeff_zero] at he
  exact top he.symm

variable {K σ : Type} [Field K] {J : Ideal (MvPolynomial σ K)}
variable {i : σ} {n : ℕ}

theorem Fresh.regular (h : Fresh J i) {p : Polynomial K} (mon : p.Monic) :
    RegularAt J (univariate i p) := by
  intro t ht
  let q := Ideal.Quotient.mkₐ K J
  have qJ : ∀ v ∈ J, q v = 0 := fun _ hv => Ideal.Quotient.eq_zero_iff_mem.mpr hv
  have he := free_kills h q qJ _ ht
  rw [map_mul,free_univariate] at he
  have vanish : freeAt q i t = 0 :=
    cancel_monic (Polynomial.Monic.map (algebraMap K (MvPolynomial σ K ⧸ J)) mon) he
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q t = 0
  rw [← put_back q i t,vanish,map_zero]

theorem build (f : Fin n → MvPolynomial σ K)
    (hf : Module.Finite K (MvPolynomial σ K ⧸ generators f))
    (s : Finset σ) (fresh : ∀ i ∈ s, Fresh J i) : Witness f J s.card := by
  induction s using Finset.induction_on generalizing J with
  | empty =>
    rw [Finset.card_empty]
    exact Witness.nil J
  | @insert i s hi ih =>
    obtain ⟨p,hp,hm⟩ := monic_in_rows f hf i
    have now : Fresh J i := fresh i (Finset.mem_insert_self i s)
    rw [Finset.card_insert_of_notMem hi]
    refine Witness.insert hm (now.regular hp) ?_
    apply ih
    intro j hj
    have ne : i ≠ j := by
      intro e
      exact hi (e.symm ▸ hj)
    have hj' : Fresh J j := fresh j (Finset.mem_insert.mpr (Or.inr hj))
    intro B _ _ f g
    exact hj'.enlarge_other ne p f g

theorem polynomial_depth [Fintype σ] (f : Fin n → MvPolynomial σ K)
    (hf : Module.Finite K (MvPolynomial σ K ⧸ generators f)) :
    Witness f ⊥ (Fintype.card σ) :=
  build f hf Finset.univ (fun i _ => fresh_empty i)

theorem finite_square [Fintype σ] (f : Fin (n+1) → MvPolynomial σ K)
    (height : Fintype.card σ = n+1)
    (hf : Module.Finite K (MvPolynomial σ K ⧸ generators f)) :
    RegularAt (generators (tail f)) (f 0) := by
  have d := polynomial_depth f hf
  rw [height] at d
  exact regular_row d

end Koszul
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
