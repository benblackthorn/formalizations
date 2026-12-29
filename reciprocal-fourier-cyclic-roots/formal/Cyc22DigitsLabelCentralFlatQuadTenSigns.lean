module

public import Cyc22DigitsLabelCentralFlatQuadSignLL
public import Cyc22DigitsLabelCentralFlatQuadSignLR
public import Cyc22DigitsLabelCentralFlatQuadSignRL
public import Cyc22DigitsLabelCentralFlatQuadSignRR

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {y t : Quartet} {A B : Signal} {u v r d : F} {N : Keys}
  {l m : Four ℤ} {z : Four ℂ}

theorem all_costs : gateTree freeNine 4 ∅ = true :=
  branch (branch flagLL flagLR) (branch flagRL flagRR)

theorem necessary_flags (ho : Outside N) (ht : Tested q y t N) :
    ∃ i, N = flags i ∨ N = reverseKeys (flags i) := by
  have he : ∀ x ∈ N, x ∈ freeNine := fun _ hx =>
    free_mem (fun e => ho.2.1 (e ▸ hx)) (fun e => ho.2.2.1 (e ▸ hx))
  have hp : proposed N := by
    simpa only [Finset.empty_union] using all_negative freeNine 4 ∅ N ho.1 he all_costs
  have hc := cost ht
  rw [basis_eq] at hc
  have hz := ((hp hc).resolve_left ho.2.2.2.1).resolve_left ho.2.2.2.2
  rcases hz with ha|hb
  · obtain ⟨i,hi⟩ := listed_at ha
    exact ⟨i,.inl hi⟩
  obtain ⟨i,hi⟩ := listed_at hb
  exact ⟨i,.inr ((reverse_twice N).symm.trans (congrArg reverseKeys hi))⟩

theorem accepted_signs (i : Fin 5) :
    Outside (flags i) ∧ Outside (reverseKeys (flags i)) ∧
    volume (basis (flags i)) = 0 ∧ volume (basis (reverseKeys (flags i))) = 0 := by
  fin_cases i <;> decide

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
