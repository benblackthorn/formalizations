module

public import Cyc22DigitsLabelCentralFlatQuadSixGate
import Mathlib.Data.Finset.BooleanAlgebra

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

/-- Channel conditions for a quartet and the marked vacant configuration. -/
abbrev Vacant4 (q : C22ProjectiveRoot) (h k : F) (y : Quartet) (T : Keys)
    (A B : Signal) :=
  ChannelsAt q Tᶜ (positions y) (bright h (cutSet h k)) (dark k (cutSet h k)) A B

/-- Signal synthesized from a two-site impulse and a shifted quartet wave. -/
abbrev voidA (q : C22ProjectiveRoot) (h k : F) (τ : ℂ) (y : Quartet) (z : Four ℂ) :=
  synth q (impulse h k τ (train4 q h y z))

/-- Nonzero four-entry word vanishing at the gap with additional residual constraints. -/
structure HWord (q : C22ProjectiveRoot) (h k : F) (y : Quartet)
    (T : Keys) (z : Four ℂ) (τ : ℂ) : Prop where
  ne : z ≠ 0
  twin : wave4 q y z (k-h) = 0
  off : ∀ x ∈ T, lamp q h k * row4 y z x + τ = 0

theorem void_value (q : C22ProjectiveRoot) (h k : F) (τ : ℂ)
    (y : Quartet) (z : Four ℂ) (x : F) :
    voidA q h k τ y z x * capWave q (h*x) = lamp q h k * row4 y z x + τ := by
  rw [voidA,impulse,drive4,sub_self,zero_mul,capWave_zero,mul_one]

theorem void_equations (hne : h ≠ k) (w : Vacant4 q h k y T A B) :
    impulse h k (ft q A h) (ft q B) = ft q A := by
  funext r
  by_cases hr : r = h
  · rw [hr,impulse_here]
  by_cases he : r ∈ fullSet h k
  · have hd : r ∈ dark k (cutSet h k) := by rw [dark,cut_restore hne]; exact he
    have hm := w.minus r hd
    rw [ft_sub,Pi.sub_apply,sub_eq_zero] at hm
    rw [impulse_neg _ _ he,hm]
  · have hb : r ∈ bright h (cutSet h k) := Finset.mem_compl.mpr (fun e =>
      (Finset.mem_insert.mp e).elim hr (fun hy => he (Finset.mem_erase.mp hy).2))
    have hp := w.plus r hb
    rw [ft_add,Pi.add_apply] at hp
    exact (impulse_pos _ _ he hr).trans (eq_neg_of_add_eq_zero_left hp).symm

theorem placed_neq (ht : T.card = 4) (hy : Separated y) (hne : h ≠ k)
    (w : Vacant4 q h k y T A B) : placed4 q h y B ≠ 0 := by
  intro he
  have hb : B = 0 := by
    funext x
    change B x = 0
    by_contra hn
    apply mul_ne_zero (capWave_ne q (h*x)) hn
    rcases Finset.mem_insert.mp (w.right x hn) with h₀|hk
    · rw [h₀]
      exact congrArg Prod.fst he
    have hh := congrArg Prod.snd he
    simp only [Sites,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · exact congrFun hh 0
    · exact congrFun hh 1
    exact congrFun hh 2
  apply w.nontrivial
  apply zero_if_one_slice w.left w.right w.plus w.minus _ (.inr hb)
  rw [Finset.card_compl,ZMod.card,ht,four_sites hy,mark_cover (reverse_band (cut_band hne)).toMarks]
  decide

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
