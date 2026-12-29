module

public import Cyc22DigitsLabelCentralFlatJetSafeMove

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

variable (q : C22ProjectiveRoot) (f : Tariff) (w : ℤ) (b c : Bool)
  {h t : F} {e : Bool} {p : F × F}

theorem punched_c (hne : h ≠ t) (hp : p ∈ routings e) (i : Fin (nC e)) (T : Keys)
    (ht : T ∈ triplesIn (cBlock e p i)) :
    entry q f w b (pinC c h t) (Sites (routed e p)) T = f ((cData e i).loss,1) := by
  obtain ⟨ha,h₃⟩ := Finset.mem_powersetCard.mp ht
  have hc := c_move hp i
  have hm := (pinC_gate q b c hne h₃ (route_clean hp)).mpr (hc.group ha)
  exact entry_read f w _ hm (pinC_not_joint hne h₃ (route_clean hp) hm)
    (hc.punched q b c hne (route_clean hp) h₃ ha)

theorem punched_r (hne : h ≠ t) (hp : p ∈ routings e) (i : Fin (nR e)) (T : Keys)
    (ht : T ∈ triplesIn (rBlock e p i)) :
    entry q f w b (pinR c h t) (Sites (routed e p)) T =
      rTicket false f (rData e i) := by
  obtain ⟨ha,h₃⟩ := Finset.mem_powersetCard.mp ht
  have hr := (r_move hp i).group (route_clean hp) h₃ ha
  have hm := (pinR_gate q b c hne h₃ (route_clean hp)).mpr hr.1
  change entry q f w b (pinR c h t) (Sites (routed e p)) T = f ((rData e i).loss,0)
  exact entry_read f w _ hm (pinR_not_joint hne h₃ (route_clean hp) hm)
    ((safe_move hp i).read q b c hne (route_clean hp) h₃ ha)

theorem c_only (hne : h ≠ t) (hp : p ∈ routings e) :
    charges q f w b (pinC c h t) (Sites (routed e p)) = cCost e f := by
  rw [charges,← c_pay hp f (entry q f w b (pinC c h t) (Sites (routed e p)))
    (punched_c q f w b c hne hp)]
  symm
  apply Finset.sum_subset (show cSheet e p ⊆ trays from
    fun _ hx => ((c_exact hp).mp hx).1)
  intro T ht hn
  have he := mt (c_exact hp).mpr hn
  have hh := mt (pinC_gate q b c hne (trays_mem.mp ht) (route_clean hp)).mp
    (fun hx => he ⟨ht,hx⟩)
  rw [entry,ite_eq_right hh]

/-- No C-site subtraction: the C and R punctures represent
different columns even for a triple lying in both families. -/
theorem r_only (hne : h ≠ t) (hp : p ∈ routings e) :
    charges q f w b (pinR c h t) (Sites (routed e p)) = rCost e false f := by
  rw [charges,← r_pay hp false f (entry q f w b (pinR c h t) (Sites (routed e p)))
    (punched_r q f w b c hne hp)]
  symm
  apply Finset.sum_subset (show rSheet e p ⊆ trays from
    fun _ hx => (r_sound hp hx).1)
  intro T ht hn
  have he := mt (r_exact hp).mpr hn
  have hh := mt (pinR_gate q b c hne (trays_mem.mp ht) (route_clean hp)).mp
    (fun hx => he ⟨ht,hx⟩)
  rw [entry,ite_eq_right hh]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
