module

public import Cyc22DigitsLabelCentralFlatQuadSlots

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

/-- Nonzero four-entry vector subject to the specified residual zeros. -/
structure Quiet4 (q : C22ProjectiveRoot) (d : Bool) (y : Quartet)
    (T : Keys) (z : Four ℂ) : Prop where
  ne : z ≠ 0
  off : ∀ x ∈ T, residual4 q (tone d) y z x = 0

/-- Major signal synthesized from a signed target of the four-site wave. -/
abbrev plain4A (q : C22ProjectiveRoot) (h : F) (d : Bool) (y : Quartet) (z : Four ℂ) :=
  synth q (target (tone d) h (train4 q h y z))

/-- Minor signal synthesized directly from the shifted four-site wave. -/
abbrev plain4B (q : C22ProjectiveRoot) (h : F) (y : Quartet) (z : Four ℂ) :=
  synth q (train4 q h y z)

theorem target_read (w : ChannelsAt q Tᶜ (positions y) (palette h d)ᶜ (palette h d) A B) :
    target (tone d) h (ft q B) = ft q A := by
  funext r
  by_cases hr : r ∈ palette h d
  · have he := w.minus r hr
    rw [ft_sub,Pi.sub_apply] at he
    rw [target_negative (palette_sound h d) _ hr]
    exact (sub_eq_zero.mp he).symm
  have hh := Finset.mem_compl.mpr hr
  have he := w.plus r hh
  rw [ft_add,Pi.add_apply] at he
  rw [target_positive (palette_sound h d) _ hh]
  exact (eq_neg_of_add_eq_zero_left he).symm

theorem quiet_of_word (ht : T.card = 4) (hy : Separated y)
    (w : ChannelsAt q Tᶜ (positions y) (palette h d)ᶜ (palette h d) A B) :
    Quiet4 q d y T (placed4 q h y B) := by
  refine ⟨placed4_nonzero ht hy w,?_⟩
  intro x hx
  have hz : A x = 0 := not_ne_iff.mp (fun he => Finset.mem_compl.mp (w.left x he) hx)
  have he := residual4_read q (tone d) h y (placed4 q h y B) x
  rw [placed4_train q h hy w.right,target_read w,synth_ft,hz,mul_zero,zero_mul] at he
  exact he.symm

theorem word_of_quiet (h : F) (hy : Separated y) (p : Quiet4 q d y T z) :
    ChannelsAt q Tᶜ (positions y) (palette h d)ᶜ (palette h d)
      (plain4A q h d y z) (plain4B q h y z) := by
  refine ⟨?_,live_four q h y z,?_,?_,fun he => live_any q h hy p.ne he.2⟩
  · intro x hx
    exact Finset.mem_compl.mpr (fun ht => mul_ne_zero hx (capWave_ne q (h*x))
      ((residual4_read q (tone d) h y z x).trans (p.off x ht)))
  · intro r hr
    rw [ft_add,Pi.add_apply,plain4A,plain4B,ft_synth,ft_synth,
      target_positive (palette_sound h d) _ hr,mul_neg,neg_add_cancel]
  intro r hr
  rw [ft_sub,Pi.sub_apply,plain4A,plain4B,ft_synth,ft_synth,
    target_negative (palette_sound h d) _ hr,sub_self]

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
