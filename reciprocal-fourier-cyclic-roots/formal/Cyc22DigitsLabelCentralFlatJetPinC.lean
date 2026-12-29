module

public import Cyc22DigitsLabelCentralFlatJetPinned
import Mathlib.Data.Finset.BooleanAlgebra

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

variable {h t : F} {y : Labels} {T A : Keys}
  {z : Vec ℂ} {j : ℕ}

/-- Adding the centre to the negative layer asks for B̂(h)=0.
Deleting t from that layer does not change the synthesized word. -/
theorem extend_center {q : C22ProjectiveRoot} (hne : h ≠ t) (hy : Clean y) (hz : act ones z = 0)
    (p : Quiet q (choiceAt h t) y T z) :
    ChannelsAt q Tᶜ (Sites y) (bright t (cutSet h t)) (dark h (cutSet h t))
      (plainA q h (choiceAt h t) y z) (plainB q h y z) := by
  have w := to_full h hy p
  refine ⟨w.left,w.right,?_,?_,w.nontrivial⟩
  · intro r hr
    rw [bright,cut_restore hne] at hr
    exact w.plus r hr
  · intro r hr
    rcases Finset.mem_insert.mp hr with he|he
    · subst r
      rw [ft_sub,Pi.sub_apply,plainA,plainB,ft_synth,ft_synth,
        target_positive (palette_sound h (choiceAt h t)) _
          (Finset.mem_compl.mpr (cut_center h t)),train_center,hz,neg_zero,sub_self]
    · exact w.minus r (Finset.mem_erase.mp he).2

variable (q : C22ProjectiveRoot) (b c : Bool)

/-- Both supports read from the identical A,B at the two masks.
This is not a claim that an arbitrary change of columns preserves them. -/
theorem center_read (hne : h ≠ t) (ht : T.card = 3) (hy : Clean y) (hc : Coupled y T) :
    (c22OrderedFourierMinor q (pairedRow b T (Sites y)) (pinC c h t)).rank = 10 ∧
    lineBin q (pairedRow b T (Sites y),pinC c h t) =
      lineBin q (pairedRow b T (Sites y),physicalColumn (c,h,choiceAt h t)) := by
  obtain ⟨r,hr,hn⟩ := anchor hy ht
  have p := quiet_normal q (choiceAt h t) hc hr hn
  have hz : act ones (normal y r) = 0 := (axle_kills _ _).1
  have wh := extend_center hne hy hz p
  have hv := pinC_valid c hne
  have hk := rank_bin (three_data b ht (three_keys hy)).1 hv.1
    (three_fit b ht (three_keys hy) hv) (place_sides b Tᶜ (Sites y))
    (place_sides c (bright t (cutSet h t)) (dark h (cutSet h t))) wh
  exact ⟨hk.1,hk.2.2.trans (ordered_triple b c h ht hy p).2.2.symm⟩

theorem center_in (hne : h ≠ t) (ht : T.card = 3) (hy : Clean y) (hc : Coupled y T) :
    (pairedRow b T (Sites y),pinC c h t) ∈ sectorMasks q 2 :=
  (three_gate b ht (three_keys hy) (pinC_valid c hne)).mpr
    (center_read q b c hne ht hy hc).1

theorem center_dead (hne : h ≠ t) (ht : T.card = 3) (hy : Clean y) (hc : Coupled y T) :
    ¬Live q (pairedRow b T (Sites y),pinC c h t) := by
  intro he
  apply column_not_live q b c h (choiceAt h t) ht hy hc
  exact (center_read q b c hne ht hy hc).2.symm.trans he.2.2

theorem CProof.punched (p : CProof y A j) (hne : h ≠ t) (hy : Clean y)
    (ht : T.card = 3) (ha : T ⊆ A) :
    lineBin q (pairedRow b T (Sites y),pinC c h t) = (j,1) :=
  (center_read q b c hne ht hy (p.group ha)).2.trans
    (p.full q b c h (choiceAt h t) hy ht ha)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
