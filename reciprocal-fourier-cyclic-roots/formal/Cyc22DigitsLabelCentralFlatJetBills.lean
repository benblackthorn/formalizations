module

public import Cyc22DigitsLabelCentralFlatJetLedger
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Multiplicity-weighted sum of column tariffs with second bin entry one. -/
abbrev cCost (e : Bool) (f : Tariff) :=
  ∑ i : Fin (nC e), ((cData e i).ways : ℤ) * f ((cData e i).loss,1)

/-- Suppress a C-intersection only when C has already been
charged. A punctured R-only branch does not suppress it. -/
abbrev rTicket (hide : Bool) (f : Tariff) (d : LinePlaque) :=
  if hide && d.onC then (0 : ℤ) else f (d.loss,0)

/-- Multiplicity-weighted sum of row tariffs over the listed row data. -/
abbrev rCost (e hide : Bool) (f : Tariff) :=
  ∑ i : Fin (nR e), ((rData e i).ways : ℤ) * rTicket hide f (rData e i)

variable {e : Bool} {p : F × F}

theorem c_pay (hp : p ∈ routings e) (f : Tariff) (g : Keys → ℤ)
    (h : ∀ i, ∀ T ∈ triplesIn (cBlock e p i), g T = f ((cData e i).loss,1)) :
    (∑ T ∈ cSheet e p, g T) = cCost e f := by
  rw [cSheet,Finset.sum_biUnion (c_apart hp),cCost]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_congr rfl (h i),Finset.sum_const,nsmul_eq_mul,c_size hp i]

theorem r_pay (hp : p ∈ routings e) (hide : Bool) (f : Tariff) (g : Keys → ℤ)
    (h : ∀ i, ∀ T ∈ triplesIn (rBlock e p i), g T = rTicket hide f (rData e i)) :
    (∑ T ∈ rSheet e p, g T) = rCost e hide f := by
  rw [rSheet,Finset.sum_biUnion (r_apart hp),rCost]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_congr rfl (h i),Finset.sum_const,nsmul_eq_mul,r_size hp i]

theorem pay_split (hp : p ∈ routings e) (g : Keys → ℤ)
    (h : ∀ T ∈ trays, T ∉ cSheet e p → T ∉ rSheet e p → g T = 0) :
    (∑ T ∈ trays, g T) = (∑ T ∈ cSheet e p, g T) +
      ∑ T ∈ rSheet e p, if T ∈ cSheet e p then 0 else g T := by
  have hc : trays.filter (fun T => T ∈ cSheet e p) = cSheet e p := by
    ext T
    rw [Finset.mem_filter]
    exact ⟨And.right,fun hx => ⟨((c_exact hp).mp hx).1,hx⟩⟩
  have hr : rSheet e p ⊆ trays := fun _ hx => (r_sound hp hx).1
  calc
    _ = ∑ T ∈ trays, ((if T ∈ cSheet e p then g T else 0) +
        if T ∈ cSheet e p then 0 else g T) := by
      refine Finset.sum_congr rfl (fun T _ => ?_)
      by_cases ht : T ∈ cSheet e p <;> simp [ht]
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,hc]
      congr 1
      symm
      apply Finset.sum_subset hr
      intro T ht hn
      by_cases hh : T ∈ cSheet e p
      · rw [ite_eq_left hh]
      · rw [ite_eq_right hh,h T ht hh hn]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
