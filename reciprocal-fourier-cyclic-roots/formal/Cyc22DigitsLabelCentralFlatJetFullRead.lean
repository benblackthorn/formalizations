module

public import Cyc22DigitsLabelCentralFlatJetPay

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

variable {T : Keys}

section
variable {q : C22ProjectiveRoot} {V : Shore} {b : Bool} {Y : Keys}

theorem entry_read (f : Tariff) (w : ℤ) (a : ℕ × ℕ)
    (hm : (pairedRow b T Y,V) ∈ sectorMasks q 2)
    (hn : ¬Joint q (pairedRow b T Y,V))
    (he : lineBin q (pairedRow b T Y,V) = a) :
    entry q f w b V Y T = f a := by
  classical
  rw [entry,ite_eq_left hm,taggedPrice,ite_eq_right hn,add_zero,he]

end

variable (q : C22ProjectiveRoot) (f : Tariff) (w : ℤ) (b c : Bool) (h : F) (d : Bool)
  {e : Bool} {p : F × F}

theorem full_sheet (hp : p ∈ routings e) (ht : T ∈ trays) :
    (pairedRow b T (Sites (routed e p)),physicalColumn (c,h,d)) ∈ sectorMasks q 2 ↔
      T ∈ cSheet e p ∨ T ∈ rSheet e p := by
  rw [geometric_gate q d b c h (route_clean hp) (trays_mem.mp ht),secant_iff,
    c_exact hp,r_exact hp,and_iff_right ht,and_iff_right ht]
  constructor
  · exact fun h => h.imp id And.left
  · rintro (hc|hr)
    · exact Or.inl hc
    · by_cases hc : Coupled (routed e p) T
      · exact Or.inl hc
      · exact Or.inr ⟨hr,hc⟩

theorem full_c (hp : p ∈ routings e) (i : Fin (nC e)) (T : Keys)
    (ht : T ∈ triplesIn (cBlock e p i)) :
    entry q f w b (physicalColumn (c,h,d)) (Sites (routed e p)) T =
      f ((cData e i).loss,1) := by
  obtain ⟨ha,h₃⟩ := Finset.mem_powersetCard.mp ht
  have hc := c_move hp i
  have hm := (geometric_gate q d b c h (route_clean hp) h₃).mpr (Or.inl (hc.group ha))
  exact entry_read f w _ hm (full_no_joint q b c h d h₃ (route_clean hp) hm)
    (hc.full q b c h d (route_clean hp) h₃ ha)

theorem full_r (hp : p ∈ routings e) (i : Fin (nR e)) (T : Keys)
    (ht : T ∈ triplesIn (rBlock e p i)) :
    (if T ∈ cSheet e p then 0 else
      entry q f w b (physicalColumn (c,h,d)) (Sites (routed e p)) T) =
      rTicket true f (rData e i) := by
  obtain ⟨ha,h₃⟩ := Finset.mem_powersetCard.mp ht
  have hr := r_move hp i
  have hg := hr.group (route_clean hp) h₃ ha
  have hh : T ∈ cSheet e p ↔ (rData e i).onC = true := by
    rw [c_exact hp,and_iff_right (trays_mem.mpr h₃)]
    exact hg.2
  cases hm : (rData e i).onC
  · have hn : T ∉ cSheet e p := mt hh.mp (by rw [hm]; decide)
    rw [ite_eq_right hn,rTicket,hm]
    have hx := (full_sheet q b c h d hp (trays_mem.mpr h₃)).mpr
      (Or.inr ((r_exact hp).mpr ⟨trays_mem.mpr h₃,hg.1⟩))
    rw [hm] at hr
    exact entry_read f w _ hx (full_no_joint q b c h d h₃ (route_clean hp) hx)
      (hr.full q b c h d (route_clean hp) h₃ ha)
  · rw [ite_eq_left (hh.mpr hm),rTicket,hm]; rfl

theorem full_charges (hp : p ∈ routings e) :
    charges q f w b (physicalColumn (c,h,d)) (Sites (routed e p)) =
      cCost e f + rCost e true f := by
  rw [charges,pay_split hp]
  · rw [c_pay hp f _ (full_c q f w b c h d hp),
      r_pay hp true f _ (full_r q f w b c h d hp)]
  · intro T ht hc hr
    have hn := mt (full_sheet q b c h d hp ht).mp (not_or.mpr ⟨hc,hr⟩)
    rw [entry,ite_eq_right hn]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
