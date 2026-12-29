module

public import Cyc22DigitsLabelCentralFlatJetTrain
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

/-- Nonzero coefficient triple whose residual vanishes on the specified sites. -/
structure Quiet (q : C22ProjectiveRoot) (d : Bool) (y : Labels)
    (T : Keys) (z : Vec ℂ) : Prop where
  ne : z ≠ 0
  off : ∀ x ∈ T, residual q (tone d) y z x = 0

/-- Major signal synthesized from the signed target of the shifted triple wave. -/
abbrev plainA (q : C22ProjectiveRoot) (h : F) (d : Bool) (y : Labels) (z : Vec ℂ) :=
  synth q (target (tone d) h (train q h y z))

/-- Minor signal synthesized from the shifted triple wave. -/
abbrev plainB (q : C22ProjectiveRoot) (h : F) (y : Labels) (z : Vec ℂ) :=
  synth q (train q h y z)

variable {q : C22ProjectiveRoot} {h : F} {d : Bool} {T : Keys} {A B : Signal}
  {y : Labels} {z : Vec ℂ}

theorem full_equations
    (w : ChannelsAt q Tᶜ (Sites y) (palette h d)ᶜ (palette h d) A B) :
    target (tone d) h (ft q B) = ft q A := by
  funext r
  by_cases hr : r ∈ palette h d
  · have he := w.minus r hr
    rw [ft_sub,Pi.sub_apply] at he
    rw [target_negative (palette_sound h d) _ hr]
    exact (sub_eq_zero.mp he).symm
  · have hh := Finset.mem_compl.mpr hr
    have he := w.plus r hh
    rw [ft_add,Pi.add_apply] at he
    rw [target_positive (palette_sound h d) _ hh]
    exact (eq_neg_of_add_eq_zero_left he).symm

theorem from_full (ht : T.card = 3) (hy : Clean y)
    (w : ChannelsAt q Tᶜ (Sites y) (palette h d)ᶜ (palette h d) A B) :
    Quiet q d y T (placed q h y B) := by
  have hc : 8 ≤ ((palette h d)ᶜ ∪ palette h d).card := by
    rw [(palette_sound h d).full,Finset.card_univ,ZMod.card]
    decide
  have hm : (Tᶜ).card = 8 := by rw [Finset.card_compl,ZMod.card,ht]
  refine ⟨placed_ne q h y (minority_ne w hm hc hy),?_⟩
  intro x hx
  have hz : A x = 0 := not_ne_iff.mp (fun he => Finset.mem_compl.mp (w.left x he) hx)
  have he := residual_read q h y (placed q h y B) (tone d) x
  rw [placed_train q h y hy w.right,full_equations w,synth_ft,hz,mul_zero,zero_mul] at he
  exact he.symm

theorem to_full (h : F) (hy : Clean y) (p : Quiet q d y T z) :
    ChannelsAt q Tᶜ (Sites y) (palette h d)ᶜ (palette h d)
      (plainA q h d y z) (plainB q h y z) := by
  refine ⟨?_,train_support q h y z,?_,?_,fun he => train_active q h hy p.ne he.2⟩
  · intro x hx
    exact Finset.mem_compl.mpr (fun ht => mul_ne_zero hx (capWave_ne q (h*x))
      ((residual_read q h y z (tone d) x).trans (p.off x ht)))
  · intro r hr
    rw [ft_add,Pi.add_apply,plainA,plainB,ft_synth,ft_synth,
      target_positive (palette_sound h d) _ hr,mul_neg,neg_add_cancel]
  · intro r hr
    rw [ft_sub,Pi.sub_apply,plainA,plainB,ft_synth,ft_synth,
      target_negative (palette_sound h d) _ hr,sub_self]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
