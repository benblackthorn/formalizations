module

public import Cyc22CapChannels
public import Cyc22PaleyBandSixUpperTables
import Mathlib.Algebra.BigOperators.Fin

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

variable {M L P N : Keys} {q : C22ProjectiveRoot} {A B : Signal}

theorem five_depend (u : IntegralDual M) (v : IntegralDual L)
    (hm : M.card = 5) (hl : L.card = 1)
    (g : ChannelsAt q M L P N A B) : (five u v P N).dependent q := by
  let a := cost q M A v
  let b := cost q L B u
  refine ⟨![a 0,a 1,a 2,a 3,a 4],b 0,?_,?_⟩
  · by_cases h : A = 0
    · obtain ⟨i,hi,he⟩ := cost_live q v u g.right (fun hb => g.nontrivial ⟨h,hb⟩)
      rw [show i = 0 by omega] at he
      exact .inl he
    obtain ⟨i,hi,he⟩ := cost_live q u v g.left h
    right
    exact ⟨⟨i,by omega⟩,by
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
        exact he⟩
  have h₁ (x : F) : value q u x 0*a 0 + value q u x 1*a 1 + value q u x 2*a 2 +
      value q u x 3*a 3 + value q u x 4*a 4 = (u.D : ℂ) * ft q A x * (v.D : ℂ) := by
    have he := cost_sum q u v g.left x
    rw [hm] at he
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at he
    exact he
  have h₂ (x : F) : value q v x 0*b 0 = (v.D : ℂ) * ft q B x * (u.D : ℂ) := by
    have he := cost_sum q v u g.right x
    rw [hl] at he
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at he
    exact he
  rintro (⟨x,hx⟩|⟨x,hx⟩)
  · have hp := g.plus x hx
    rw [ft_add,Pi.add_apply] at hp
    rw [Fin.sum_univ_five]
    change value q u x 0*a 0 + value q u x 1*a 1 + value q u x 2*a 2 +
      value q u x 3*a 3 + value q u x 4*a 4 + value q v x 0*b 0 = 0
    rw [h₁,h₂,eq_neg_of_add_eq_zero_left hp]
    ring
  · have hn := g.minus x hx
    rw [ft_sub,Pi.sub_apply] at hn
    rw [Fin.sum_univ_five]
    let f := atInt (capWave q 1 - 1)
    change value q u x 0*a 0 + value q u x 1*a 1 + value q u x 2*a 2 +
      value q u x 3*a 3 + value q u x 4*a 4 + f (-(row v 0 x))*b 0 = 0
    rw [map_neg,neg_mul]
    change value q u x 0*a 0 + value q u x 1*a 1 + value q u x 2*a 2 +
      value q u x 3*a 3 + value q u x 4*a 4 + -(value q v x 0*b 0) = 0
    rw [h₁,h₂,sub_eq_zero.mp hn]
    ring

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
