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

theorem four_depend (u : IntegralDual M) (v : IntegralDual L)
    (hm : M.card = 4) (hl : L.card = 2)
    (g : ChannelsAt q M L P N A B) : (four u v P N).dependent q := by
  let a := cost q M A v
  let b := cost q L B u
  refine ⟨![a 0,a 1,a 2,b 0,b 1],a 3,?_,?_⟩
  · by_cases h : A = 0
    · obtain ⟨i,hi,he⟩ := cost_live q v u g.right (fun hb => g.nontrivial ⟨h,hb⟩)
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact .inr ⟨3,he⟩
      · exact .inr ⟨4,he⟩
    obtain ⟨i,hi,he⟩ := cost_live q u v g.left h
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
    · exact .inr ⟨0,he⟩
    · exact .inr ⟨1,he⟩
    · exact .inr ⟨2,he⟩
    · exact .inl he
  rintro (⟨x,hx⟩|⟨x,hx⟩)
  · have ha := cost_sum q u v g.left x
    have hb := cost_sum q v u g.right x
    rw [hm] at ha
    rw [hl] at hb
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at ha hb
    have hp := g.plus x hx
    rw [ft_add,Pi.add_apply] at hp
    rw [Fin.sum_univ_five]
    change value q u x 0*a 0 + value q u x 1*a 1 + value q u x 2*a 2 +
      value q v x 0*b 0 + value q v x 1*b 1 + value q u x 3*a 3 = 0
    calc
      _ = (value q u x 0*a 0 + value q u x 1*a 1 + value q u x 2*a 2 +
        value q u x 3*a 3) + (value q v x 0*b 0 + value q v x 1*b 1) := by ring
      _ = 0 := by
        dsimp only [a,b]
        rw [ha,hb,eq_neg_of_add_eq_zero_left hp]
        ring
  · have ha := cost_sum q u v g.left x
    have hb := cost_sum q v u g.right x
    rw [hm] at ha
    rw [hl] at hb
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at ha hb
    have hn := g.minus x hx
    rw [ft_sub,Pi.sub_apply] at hn
    rw [Fin.sum_univ_five]
    let f := atInt (capWave q 1 - 1)
    change value q u x 0*a 0 + value q u x 1*a 1 + value q u x 2*a 2 +
      f (-(row v 0 x))*b 0 + f (-(row v 1 x))*b 1 + value q u x 3*a 3 = 0
    rw [map_neg,map_neg]
    change value q u x 0*a 0 + value q u x 1*a 1 + value q u x 2*a 2 +
      -(value q v x 0)*b 0 + -(value q v x 1)*b 1 + value q u x 3*a 3 = 0
    calc
      _ = (value q u x 0*a 0 + value q u x 1*a 1 + value q u x 2*a 2 +
        value q u x 3*a 3) - (value q v x 0*b 0 + value q v x 1*b 1) := by ring
      _ = 0 := by
        dsimp only [a,b]
        rw [ha,hb,sub_eq_zero.mp hn]
        ring

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
