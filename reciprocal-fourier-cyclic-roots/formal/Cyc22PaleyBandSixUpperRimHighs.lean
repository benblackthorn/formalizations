module

import Cyc22SixColumnSign
public import Cyc22PaleyBandSixUpperRimGate
public import Cyc22PaleyBandSixTones
import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → short
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
  renaming choice → opposite_or_equal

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

namespace Rim

open Tied

variable {P M : Keys} {s A B b c d : F} {f g : Tape}

theorem identify_four {u v : F} (hp : P.card = 4)
    (h : ∀ x ∈ P, (x^2-u^2)*(x^2-v^2) = 0) :
    P = {u,-u,v,-v} := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases mul_eq_zero.mp (h x hx) with h'|h'
    · rcases opposite_or_equal (sub_eq_zero.mp h') with e|e
      · exact .inl e
      · exact .inr (.inl e)
    · exact .inr (.inr (opposite_or_equal (sub_eq_zero.mp h')))
  · rw [hp]
    exact Finset.card_le_four

theorem read_highs (hp : P.card = 4) (p : Quartic P s A s B)
    (hs : s = 0) (hAB : (A = 3 ∧ B = 4) ∨ (A = 9 ∧ B = 3)) :
    ∃ t, P = Residues.highs t := by
  subst s
  rcases hAB with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨true,identify_four (u := 4) (v := 5) hp ?_⟩
    intro x hx
    calc
      _ = x^4+3*x^2+4 := by
        refine Reduce.eleven (-4*x^2+36) ?_
        ring
      _ = 0 := by rw [p x hx]; ring
  · refine ⟨false,identify_four (u := 2) (v := 3) hp ?_⟩
    intro x hx
    calc
      _ = x^4+9*x^2+3 := by
        refine Reduce.eleven (-2*x^2+3) ?_
        ring
      _ = 0 := by rw [p x hx]; ring

theorem paley_highs (hm : M.card = 5) (x : Quintic M 0 0 b c d)
    (hp : P.card = 4) (hd : Disjoint P short) (p : Quartic P s A s B)
    (v : Initial f s A B) (h : FiveLaw P short 0 0 b c d f g) :
    ∃ t, P = Residues.highs t := by
  have he := paley_prescribed hm x (joint hp hd p) v h
  subst B
  obtain ⟨hs,hAB⟩ := all_gates s A v.unit (identity_cut hp p)
  exact read_highs hp p hs hAB

end Rim

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
