module

public import RFT41C14SweepCell

public section

/- Common-denominator reduction in this one-inverse algebra. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Sweep
open scoped Classical
open Recurrence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Plan
open Polynomial Comparison
variable (D : Plan ι)

theorem clear_denominator :
    Clears (D.pivot) (D.den (D.pivot)) := by
  let t := D.pivot
  let δ := D.den t
  let P := D.den (X : Polynomial ℂ)
  have hP : aeval t P = δ := by
    unfold P
    rw [D.natural,aeval_X]
  refine ⟨⟨P,hP⟩,?_⟩
  intro a
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) (D.pairIdeal) a
  let q := Ideal.Quotient.mkₐ ℂ (D.pairIdeal)
  change ∃ n : ℕ, ∃ p : Polynomial ℂ, δ^n * q r = aeval t p
  induction r using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,C c,?_⟩
    rw [pow_zero,one_mul,aeval_C]
    exact q.commutes c
  | add r u hr hu =>
    obtain ⟨m,p,hp⟩ := hr
    obtain ⟨n,v,hv⟩ := hu
    refine ⟨m+n,P^n*p + P^m*v,?_⟩
    rw [map_add,map_add,map_mul,map_mul,map_pow,map_pow,hP,← hp,← hv,pow_add]
    ring
  | mul_X r i hr =>
    obtain ⟨m,p,hp⟩ := hr
    rw [map_mul]
    cases i with
    | false =>
      refine ⟨m,p*X,?_⟩
      change δ^m*(q r*t) = _
      rw [map_mul,aeval_X,← mul_assoc,hp]
    | true =>
      refine ⟨m+1,p,?_⟩
      have den : D.Bslot * δ = 1 := D.denominator
      change δ^(m+1)*(q r * D.Bslot) = _
      calc
        _ = δ^m * q r * (D.Bslot * δ) := by rw [pow_succ]; ring
        _ = _ := by rw [den,mul_one,hp]

end Plan
end Deletion.Sweep
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
