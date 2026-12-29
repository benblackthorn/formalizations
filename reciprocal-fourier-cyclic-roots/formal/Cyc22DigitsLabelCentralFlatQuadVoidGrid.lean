module

public import Cyc22DigitsLabelCentralFlatQuadVacancy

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

theorem from_void (hne : h ≠ k) (ht : T.card = 4) (hy : Separated y)
    (w : Vacant4 q h k y T A B) :
    HWord q h k y T (placed4 q h y B) (ft q A h) := by
  have m := (reverse_band (cut_band hne)).toMarks
  refine ⟨placed_neq ht hy hne w,?_,?_⟩
  · have he : k ∈ bright h (cutSet h k) ∩ dark k (cutSet h k) := by
      rw [mark_inter m]; exact Finset.mem_singleton_self _
    have hp := w.plus k (Finset.mem_inter.mp he).1
    have hn := w.minus k (Finset.mem_inter.mp he).2
    rw [ft_add,Pi.add_apply] at hp
    rw [ft_sub,Pi.sub_apply] at hn
    change train4 q h y (placed4 q h y B) k = 0
    rw [placed4_train q h hy w.right]
    exact (split_zero hp hn).2
  · intro x hx
    have hz : A x = 0 := not_ne_iff.mp (fun he => Finset.mem_compl.mp (w.left x he) hx)
    have he := void_value q h k (ft q A h) y (placed4 q h y B) x
    rw [voidA,placed4_train q h hy w.right,void_equations hne w,
      synth_ft,hz,mul_zero,zero_mul] at he
    exact he.symm

theorem to_void (hne : h ≠ k) (hy : Separated y) (p : HWord q h k y T z τ) :
    Vacant4 q h k y T (voidA q h k τ y z) (plain4B q h y z) := by
  refine ⟨?_,live_four q h y z,?_,?_,fun he => live_any q h hy p.ne he.2⟩
  · intro x hx
    exact Finset.mem_compl.mpr (fun ht => mul_ne_zero hx (capWave_ne q (h*x))
      ((void_value q h k τ y z x).trans (p.off x ht)))
  · intro r hr
    have hb := Finset.mem_compl.mp hr
    rw [ft_add,Pi.add_apply,voidA,plain4B,ft_synth,ft_synth]
    by_cases he : r = k
    · have hz : train4 q h y z k = 0 := p.twin
      rw [he,impulse_neg _ _ (cut_mark hne),hz,mul_zero,add_zero]
    · have hn : r ∉ fullSet h k := fun e =>
        hb (Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr ⟨he,e⟩)))
      have hd : r ≠ h := fun e => hb (Finset.mem_insert.mpr (.inl e))
      rw [impulse_pos _ _ hn hd,mul_neg,neg_add_cancel]
  · intro r hr
    rw [dark,cut_restore hne] at hr
    rw [ft_sub,Pi.sub_apply,voidA,plain4B,ft_synth,ft_synth,impulse_neg _ _ hr,sub_self]

theorem void_gate (q : C22ProjectiveRoot) (b c : Bool)
    (hne : h ≠ k) (ht : T.card = 4) (hy : Separated y) :
    (pairedRow b T (positions y),pinR c h k) ∈ sectorMasks q 6 ↔
      ∃ z τ, HWord q h k y T z τ := by
  have hv := (pin_data c hne).2
  have h₃ := four_sites hy
  rw [six_fit b ht h₃ hv]
  rw [channels_iff (four_data b ht h₃).1 hv.1 (band_fit b ht h₃ hv)
    (place_sides b Tᶜ (positions y)) (place_sides c (bright h (cutSet h k)) (dark k (cutSet h k)))]
  exact ⟨fun ⟨_,_,w⟩ => ⟨_,_,from_void hne ht hy w⟩,
    fun ⟨_,_,p⟩ => ⟨_,_,to_void hne hy p⟩⟩

theorem void_read (b c : Bool) (hne : h ≠ k) (ht : T.card = 4) (hy : Separated y)
    (p : HWord q h k y T z τ) :
    (c22OrderedFourierMinor q (pairedRow b T (positions y)) (pinR c h k)).rank = 10 ∧
    loss q (sites (pairedRow b T (positions y),pinR c h k)) = 1 ∧
    lineBin q (pairedRow b T (positions y),pinR c h k) =
      channelBin q (voidA q h k τ y z) (plain4B q h y z) := by
  have hv := (pin_data c hne).2
  have h₃ := four_sites hy
  exact rank_bin (four_data b ht h₃).1 hv.1 (band_fit b ht h₃ hv)
    (place_sides b Tᶜ (positions y)) (place_sides c (bright h (cutSet h k)) (dark k (cutSet h k)))
    (to_void hne hy p)

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
