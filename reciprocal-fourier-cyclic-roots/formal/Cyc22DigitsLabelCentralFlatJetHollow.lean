module

public import Cyc22DigitsLabelCentralFlatJetHoleGate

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

open C22Digits.Center (scale_ne)
variable {q : C22ProjectiveRoot} {h t r x : F} {y : Labels} {T : Keys}
  {z : Vec ℂ} {τ : ℂ}

theorem Hollow.delta (p : Hollow q h t y T z τ) (hr : r ∈ T) (hx : x ∈ T) :
    act (ray y r x) z = 0 := by
  have he := sub_eq_zero.mpr ((p.off x hx).trans (p.off r hr).symm)
  rw [add_sub_add_right_eq_sub,← mul_sub] at he
  rw [ray,act_minus]
  exact (mul_eq_zero.mp he).resolve_left (scale_ne q (tone_ne _))

theorem Hollow.row (p : Hollow q h t y T z τ) (hne : h ≠ t)
    (ht : T.card = 3) (hy : Clean y) : RowLine y T := by
  obtain ⟨u,hu,v,hv,hn⟩ := separated hy ht
  refine ⟨u,hu,v,hv,hn,fun x hx => ?_⟩
  by_contra hbad
  have hz := three_zero p.ne p.twin (p.delta hu hv) (p.delta hu hx)
  exact independent hy (sub_ne_zero.mpr hne.symm)
    (SteadyVec.axis (steady_ray q y u v) (steady_ray q y u x)) hbad
    ((axle_eval _ _ _).trans hz)

variable {b c : Bool}

theorem pinR_only (hne : h ≠ t) (ht : T.card = 3) (hy : Clean y)
    (hm : (pairedRow b T (Sites y),pinR c h t) ∈ sectorMasks q 2) : RowLine y T := by
  obtain ⟨_,_,p⟩ := (hole_gate q b c hne ht hy).mp hm
  exact p.row hne ht hy

/-- Complement at the same q before invoking the R necessity
on exchanged row triples. No support is transported by rank. -/
theorem pinC_gate (q : C22ProjectiveRoot) (b c : Bool)
    (hne : h ≠ t) (ht : T.card = 3) (hy : Clean y) :
    (pairedRow b T (Sites y),pinC c h t) ∈ sectorMasks q 2 ↔ Coupled y T := by
  refine ⟨?_,center_in q b c hne ht hy⟩
  intro hm
  obtain ⟨w,hw,rfl⟩ := pack_three ht
  have hr := (pin_transfer q b c ht (three_keys hy) hne).mp hm
  exact line_swap (pinR_only hne (three_keys hy) hw hr)

theorem pinC_not_joint (hne : h ≠ t) (ht : T.card = 3) (hy : Clean y)
    (hm : (pairedRow b T (Sites y),pinC c h t) ∈ sectorMasks q 2) :
    ¬Joint q (pairedRow b T (Sites y),pinC c h t) :=
  fun hj => center_dead q b c hne ht hy ((pinC_gate q b c hne ht hy).mp hm) hj.1

theorem pinR_not_joint (hne : h ≠ t) (ht : T.card = 3) (hy : Clean y)
    (hm : (pairedRow b T (Sites y),pinR c h t) ∈ sectorMasks q 2) :
    ¬Joint q (pairedRow b T (Sites y),pinR c h t) := by
  intro hj
  obtain ⟨w,hw,rfl⟩ := pack_three ht
  have hs := center_dead q (!b) (!c) (h := h) (t := t) hne (three_keys hy) hw
    (line_swap (pinR_only hne ht hy hm))
  have hl := hj.2
  rw [pin_complement] at hl
  exact hs hl

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
