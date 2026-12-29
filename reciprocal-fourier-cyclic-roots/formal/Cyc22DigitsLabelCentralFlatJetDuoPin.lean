module

public import Cyc22DigitsLabelCentralFlatJetDuoMoment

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

theorem Duo.plus_mark (m : Duo u v h k N) : Marks v k (insert u N) :=
  ⟨m.vk,fun e => (Finset.mem_insert.mp e).elim m.uv.symm m.vn,
    fun e => (Finset.mem_insert.mp e).elim m.uk.symm m.kn⟩

theorem Duo.minus_mark (m : Duo u v h k N) : Marks v k (insert h N) :=
  ⟨m.vk,fun e => (Finset.mem_insert.mp e).elim m.vh m.vn,
    fun e => (Finset.mem_insert.mp e).elim m.hk.symm m.kn⟩

/-- Entry point of the sector-2 exclusion, with its exact
bounds and the same ordered row relation. No assumptions on
an abstract list of exceptional masks. -/
theorem pin_channel (hy : Clean y) (ht : Clean t)
    (m : Marks v k N) (hl : 3 ≤ N.card) (hu : N.card ≤ 4)
    (w : ChannelsAt q (Sites t)ᶜ (Sites y) (bright k N) (dark v N) A B) :
    IsPin v k N :=
  forced_pin q ⟨m,by omega,hu⟩ hl hy ht (integral_border ht hy m w)

theorem no_three_pin (hy : Clean y) (ht : Clean t)
    (m : Marks v k N) (hc : N.card = 3)
    (w : ChannelsAt q (Sites t)ᶜ (Sites y) (bright k N) (dark v N) A B) : False := by
  have hh := pin_channel hy ht m (by omega) (by omega) w
  rcases hh with rfl|rfl
  · exact (by decide : 3 ≠ 4) (hc.symm.trans (cut_card m.apart))
  exact (by decide : 3 ≠ 4) (hc.symm.trans (cut_card m.apart.symm))

/-- e=4. Either extra zero replaces a copy of u on
that same side, and both resulting signs have size three. -/
theorem four_hole (hy : Clean y) (ht : Clean t) (m : Duo u v h k N)
    (hc : N.card = 2) (w : DuoAt q y t u v h k N A B) :
    ft q (A+B) h ≠ 0 ∧ ft q (A-B) h ≠ 0 := by
  constructor
  · intro he
    exact no_three_pin hy ht m.plus_mark (by rw [Finset.card_insert_of_notMem m.un,hc])
      (keep_plus_same m w he)
  intro he
  exact no_three_pin hy ht m.minus_mark (by rw [Finset.card_insert_of_notMem m.hn,hc])
    (keep_minus_same m w he)

/-- e=5. A positive zero replaces a negative copy of u.
A negative zero allows either negative double copy to be
removed, forcing two distinct doubles with the same hole. -/
theorem five_hole (hy : Clean y) (ht : Clean t) (m : Duo u v h k N)
    (hc : N.card = 3) (w : DuoAt q y t u v h k N A B) :
    ft q (A+B) h ≠ 0 ∧ ft q (A-B) h ≠ 0 := by
  constructor
  · intro he
    exact no_three_pin hy ht ⟨m.vk,m.vn,m.kn⟩ hc (keep_plus_other m w he)
  intro he
  have hi : (insert h N).card = 4 := by rw [Finset.card_insert_of_notMem m.hn,hc]
  have hp := pin_channel hy ht m.rev.minus_mark (by omega) hi.le
    (keep_minus_same m.rev (rev_at w) he)
  have hq := pin_channel hy ht m.minus_mark (by omega) hi.le
    (keep_minus_same m w he)
  exact m.uv (fixed_hole m.uk m.vk hp hq)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
