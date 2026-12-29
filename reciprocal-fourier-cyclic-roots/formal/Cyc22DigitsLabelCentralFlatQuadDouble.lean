module

public import Cyc22DigitsLabelCentralFlatQuadVoidGrid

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

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

variable {u k : F} {τ : ℂ} {b c : Bool} {U V : Shore} {N : Keys}

theorem double_word {q : C22ProjectiveRoot} (hne : h ≠ k) (hy : Separated y) (hz : total4 z = 0)
    (p : Quiet4 q (choiceAt h k) y T z) :
    ChannelsAt q Tᶜ (positions y) (bright k (cutSet h k)) (dark h (cutSet h k))
      (plain4A q h (choiceAt h k) y z) (plain4B q h y z) := by
  have w := word_of_quiet h hy p
  refine ⟨w.left,w.right,?_,?_,w.nontrivial⟩
  · intro r hr
    rw [bright,cut_restore hne] at hr
    exact w.plus r hr
  · intro r hr
    rcases Finset.mem_insert.mp hr with he|he
    · subst r
      rw [ft_sub,Pi.sub_apply,plain4A,plain4B,ft_synth,ft_synth,
        target_positive (palette_sound h (choiceAt h k)) _
          (Finset.mem_compl.mpr (cut_center h k)),train_center4,hz,neg_zero,sub_self]
    · exact w.minus r (Finset.mem_erase.mp he).2

theorem double_bill (b c : Bool) (hne : h ≠ k) (ht : T.card = 4) (hy : Separated y)
    (hz : total4 z = 0) (p : Quiet4 q (choiceAt h k) y T z) :
    (pairedRow b T (positions y),pinC c h k) ∈ sectorMasks q 6 ∧
    lineBin q (pairedRow b T (positions y),pinC c h k) =
      lineBin q (pairedRow b T (positions y),physicalColumn (c,h,choiceAt h k)) := by
  have hv := (pin_data c hne).1
  have hw := double_word hne hy hz p
  have hs := four_sites hy
  have he := rank_bin (four_data b ht hs).1 hv.1 (band_fit b ht hs hv)
    (place_sides b Tᶜ (positions y))
    (place_sides c (bright k (cutSet h k)) (dark h (cutSet h k))) hw
  exact ⟨(six_fit b ht hs hv).mpr he.1,he.2.2.trans (four_read b c h ht hy p).2.2.symm⟩

theorem card_double (q : C22ProjectiveRoot) (b c : Bool) (hn : h ≠ k)
    (r : F) (ha : a ≠ 0) (i : Fin 4) (j : Fin (nCard i)) :
    let p := (pairedRow b (positions (shift4 r a (pocket i j)))
        (positions (shift4 r a (cloud i))),pinC c h k)
    p ∈ sectorMasks q 6 ∧ lineBin q p = directed i j := by
  obtain ⟨ht,hz,_⟩ := tickets i j
  obtain ⟨_,_,hr⟩ := ticket_paid q b c h (choiceAt h k) r ha (cloud_clean i) ht hz
  obtain ⟨z,hp,hs⟩ := hr rfl
  have hu := double_bill b c hn (four_sites (shift_clean r ha ht))
    (shift_clean r ha (cloud_clean i)) hs hp
  exact ⟨hu.1,hu.2.trans (card_paid q b c h (choiceAt h k) r ha i j).2.1⟩

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
