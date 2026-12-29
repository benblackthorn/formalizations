module

public import Cyc22DigitsLabelCentralFlatJetVoid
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

variable {q : C22ProjectiveRoot} {h t : F} {y : Labels} {T : Keys}
  {A B : Signal} {z : Vec ℂ} {τ : ℂ}

theorem from_hole (hne : h ≠ t) (ht : T.card = 3) (hy : Clean y)
    (w : HoleChannels q h t y T A B) :
    Hollow q h t y T (placed q h y B) (ft q A h) := by
  have m := (reverse_band (cut_band hne)).toMarks
  have hc : 8 ≤ (bright h (cutSet h t) ∪ dark t (cutSet h t)).card := by
    rw [mark_cover m]; decide
  have hm : (Tᶜ).card = 8 := by rw [Finset.card_compl,ZMod.card,ht]
  refine ⟨placed_ne q h y (minority_ne w hm hc hy),?_,?_⟩
  · have he : t ∈ bright h (cutSet h t) ∩ dark t (cutSet h t) := by
      rw [mark_inter m]; exact Finset.mem_singleton_self _
    have hp := w.plus t (Finset.mem_inter.mp he).1
    have hn := w.minus t (Finset.mem_inter.mp he).2
    rw [ft_add,Pi.add_apply] at hp
    rw [ft_sub,Pi.sub_apply] at hn
    change train q h y (placed q h y B) t = 0
    rw [placed_train q h y hy w.right]
    exact (split_zero hp hn).2
  · intro x hx
    have hz : A x = 0 := not_ne_iff.mp (fun he => Finset.mem_compl.mp (w.left x he) hx)
    have he := impulse_value q h t (ft q A h) y (placed q h y B) x
    rw [holeA,placed_train q h y hy w.right,hole_equations hne w,
      synth_ft,hz,mul_zero,zero_mul] at he
    exact he.symm

theorem to_hole (hne : h ≠ t) (hy : Clean y) (p : Hollow q h t y T z τ) :
    HoleChannels q h t y T (holeA q h t τ y z) (plainB q h y z) := by
  refine ⟨?_,train_support q h y z,?_,?_,fun he => train_active q h hy p.ne he.2⟩
  · intro x hx
    exact Finset.mem_compl.mpr (fun ht => mul_ne_zero hx (capWave_ne q (h*x))
      ((impulse_value q h t τ y z x).trans (p.off x ht)))
  · intro r hr
    have hb := Finset.mem_compl.mp hr
    rw [ft_add,Pi.add_apply,holeA,plainB,ft_synth,ft_synth]
    by_cases he : r = t
    · have hz : train q h y z t = 0 := p.twin
      rw [he,impulse_neg _ _ (cut_mark hne),hz,mul_zero,add_zero]
    · have hn : r ∉ fullSet h t := fun e =>
        hb (Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr ⟨he,e⟩)))
      have hd : r ≠ h := fun e => hb (Finset.mem_insert.mpr (.inl e))
      rw [impulse_pos _ _ hn hd,mul_neg,neg_add_cancel]
  · intro r hr
    rw [dark,cut_restore hne] at hr
    rw [ft_sub,Pi.sub_apply,holeA,plainB,ft_synth,ft_synth,impulse_neg _ _ hr,sub_self]

theorem hole_gate (q : C22ProjectiveRoot) (b c : Bool)
    (hne : h ≠ t) (ht : T.card = 3) (hy : Clean y) :
    (pairedRow b T (Sites y),pinR c h t) ∈ sectorMasks q 2 ↔
      ∃ z τ, Hollow q h t y T z τ := by
  have hv := pinR_valid c hne
  have h₃ := three_keys hy
  rw [three_gate b ht h₃ hv]
  rw [channels_iff (three_data b ht h₃).1 hv.1 (three_fit b ht h₃ hv)
    (place_sides b Tᶜ (Sites y)) (place_sides c (bright h (cutSet h t)) (dark t (cutSet h t)))]
  exact ⟨fun ⟨_,_,w⟩ => ⟨_,_,from_hole hne ht hy w⟩,
    fun ⟨_,_,p⟩ => ⟨_,_,to_hole hne hy p⟩⟩

theorem hole_read (b c : Bool) (hne : h ≠ t) (ht : T.card = 3) (hy : Clean y)
    (p : Hollow q h t y T z τ) :
    (c22OrderedFourierMinor q (pairedRow b T (Sites y)) (pinR c h t)).rank = 10 ∧
    loss q (sites (pairedRow b T (Sites y),pinR c h t)) = 1 ∧
    lineBin q (pairedRow b T (Sites y),pinR c h t) =
      channelBin q (holeA q h t τ y z) (plainB q h y z) := by
  have hv := pinR_valid c hne
  have h₃ := three_keys hy
  exact rank_bin (three_data b ht h₃).1 hv.1 (three_fit b ht h₃ hv)
    (place_sides b Tᶜ (Sites y)) (place_sides c (bright h (cutSet h t)) (dark t (cutSet h t)))
    (to_hole hne hy p)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
