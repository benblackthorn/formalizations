module

public import Cyc22PaleySixFieldCubic
public import Cyc22PaleyNineMask
public import Cyc22LiteralResidualTransposeRank
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

theorem real_square {V : Shore} (hv : V.card = 7) (hm : majority V = 5)
    (a b : ℕ) (hs : a+b = 6) (ha : a ≤ 5) (hb : b ≤ 2) :
    ∃ W ⊆ V, W.card = 6 ∧ majority W = a := by
  have ht := key_total V
  have hk := key_majority V
  obtain ⟨e,o,h₀,h₁,he,ho⟩ : ∃ e o, e ≤ (keys V 0).card ∧ o ≤ (keys V 1).card ∧
      e+o = 6 ∧ max e o = a := by
    by_cases h : (keys V 0).card = 5
    · exact ⟨a,b,by omega,by omega,hs,by omega⟩
    · exact ⟨b,a,by omega,by omega,by omega,by omega⟩
  obtain ⟨E,hE,hc⟩ := Finset.exists_subset_card_eq h₀
  obtain ⟨O,hO,hd⟩ := Finset.exists_subset_card_eq h₁
  refine ⟨pack E O,?_,?_,?_⟩
  · have hw : pack E O ⊆ pack (keys V 0) (keys V 1) :=
      pack_sub (by rw [pack_even]; exact hE) (by rw [pack_odd]; exact hO)
    rwa [pack_keys] at hw
  · rw [pack_size,hc,hd,he]
  · rw [← key_majority,pack_even,pack_odd,hc,hd,ho]

theorem transpose_fault {q : C22ProjectiveRoot} {U V : Shore}
    (hv : V.card = 7) (hm : majority V = 5)
    (hu : (keys U 0 ∪ keys U 1).card = 6)
    (hr : (c22OrderedFourierMinor q U V).rank < 6)
    (a b : ℕ) (hs : a+b = 6) (ha : a ≤ 5) (hb : b ≤ 2) :
    Fault a b (keys U 0) (keys U 1) := by
  obtain ⟨W,hw,hc,hd⟩ := real_square hv hm a b hs ha hb
  have ht := submask_rank q hw (Finset.Subset.refl U)
  rw [c22OrderedFourierMinor_rank_swap q U V] at ht
  exact actual_fault (q := q) (U := W) (V := U) (by omega) hd.symm (by omega)
    (by omega) (by omega)

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
