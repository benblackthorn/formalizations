module

public import Cyc22DigitsLabelCentralFlatJetDuoRatePair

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

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

/-- Column rate requirement for every double marking of a three-key set. -/
abbrev FiveRates (q : C22ProjectiveRoot) :=
  ∀ {u v h k : F} {N : Keys}, Duo u v h k N → N.card = 3 → ColumnRate q u v h k N

theorem five_major (hy : Clean y) (ht : Clean t) (m : Duo u v h k N)
    (hc : N.card = 3) (w : DuoAt q y t u v h k N A B)
    (hr : FiveRates q) : live A = (Sites t)ᶜ :=
  saturated_of_pair ht w (rate_yields_pair hy (hr m hc))

theorem four_filled (hr : FiveRates q) : Filled q 4 := by
  rintro ⟨U,V⟩ hm
  obtain ⟨b,c,y,t,u,v,h,k,N,A,B,hy,ht,m,rfl,rfl,w⟩ := duo_labels (.inr rfl) hm
  have hs := (sector_mem.mp hm).2
  have hb := (three_data b (three_keys ht) (three_keys hy)).2
  obtain ⟨_,he,hd⟩ := m.data c
  simp only [sector,hb,hd,he,ite_eq_right (by decide : (3 : ℕ) ≠ 2),ite_true,
    ite_eq_right (by decide : ¬ (2 : ℕ) < 2)] at hs
  have hc : N.card = 3 := by
    have hl := m.low
    have hu := m.high
    split at hs
    · exact False.elim ((by decide : (3 : Fin 8) ≠ 4) hs)
    omega
  rw [(duo_line b c hy ht m w).2,five_major hy ht m hc w hr,majority_eight ht]

/-- Neither the scalar signs nor the cardinality are
certified just by this reduction. -/
theorem four_checkpoint (hr : FiveRates q) :
    SectorCheck q 4 ↔ (sectorMasks q 4).card = 338800 := by
  constructor
  · intro hs
    have hm := hs (fun _ => 1) 0
    rw [(four_filled hr).cost,show bill (rates 4) (fun _ => 1) 0 = 338800 by decide] at hm
    simp only [add_zero,mul_one] at hm
    omega
  intro hc f w
  rw [(four_filled hr).cost,hc]
  change ((338800 : ℕ) : ℤ) * (f (0,0)+w) =
    (96800+242000)*f (0,0)+0*f (1,0)+0*f (0,1)+0*f (2,1)+(96800+242000)*w
  norm_num; ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
