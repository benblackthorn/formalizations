module

public import Cyc22DigitsLabelCentralFlatJetDuoPrime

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

theorem duo_gap (hy : Clean y) (ht : Clean t) (m : Duo u v h k N)
    (w : DuoAt q y t u v h k N A B) {r : F} (hr : r ∉ highSide h k N ∪ lowSide u v N) :
    ft q (A+B) r ≠ 0 ∧ ft q (A-B) r ≠ 0 := by
  have hr' := Finset.mem_compl.mpr hr
  rw [m.holes,Finset.mem_insert,Finset.mem_singleton] at hr'
  have hc : N.card = 2 ∨ N.card = 3 := by
    have hl := m.low
    have hu := m.high
    omega
  rcases hr' with rfl|rfl
  · exact hc.elim (fun e => four_hole hy ht m e w) (fun e => five_hole hy ht m e w)
  exact hc.elim (fun e => four_hole hy ht m.turn e (turn_at w))
    (fun e => five_hole hy ht m.turn e (turn_at w))

theorem duo_outputs (hy : Clean y) (ht : Clean t) (m : Duo u v h k N)
    (w : DuoAt q y t u v h k N A B) :
    live (ft q (A+B)) = (highSide h k N)ᶜ ∧
    live (ft q (A-B)) = (lowSide u v N)ᶜ := by
  constructor <;> ext r <;> rw [live_mem,Finset.mem_compl]
  · refine ⟨fun he hr => he (w.plus r hr),?_⟩
    intro hn he
    by_cases hm : r ∈ lowSide u v N
    · exact hn (duo_extra hy ht m w he (w.minus r hm)).1
    exact (duo_gap hy ht m w (fun e => (Finset.mem_union.mp e).elim hn hm)).1 he
  refine ⟨fun he hr => he (w.minus r hr),?_⟩
  intro hn he
  by_cases hm : r ∈ highSide h k N
  · exact hn (duo_extra hy ht m w (w.plus r hm) he).2
  exact (duo_gap hy ht m w (fun e => (Finset.mem_union.mp e).elim hm hn)).2 he

/-- Both physical output supports and every minority row
are forced. No saturation of the majority row is assumed. -/
theorem duo_readback (hy : Clean y) (ht : Clean t) (m : Duo u v h k N)
    (w : DuoAt q y t u v h k N A B) :
    channelBin q A B = (8-(live A).card,0) := by
  obtain ⟨hp,hm⟩ := duo_outputs hy ht m w
  rw [channelBin,duo_minority hy ht m w,three_keys hy,hp,hm,Finset.card_compl,
    m.sizes.1,Finset.card_compl,m.sizes.2,ZMod.card]
  have hn := m.high
  apply Prod.ext <;> dsimp only <;> omega

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
