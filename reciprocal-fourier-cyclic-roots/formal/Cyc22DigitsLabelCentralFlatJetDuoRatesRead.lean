module

public import Cyc22DigitsLabelCentralFlatJetDuoExpansion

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

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

theorem rate_read {d l x z : F} (hd : d ≠ 0) (he : d*x-l*z = 0) :
    x = fastRatio l d*z := by
  apply mul_left_cancel₀ hd
  rw [← mul_assoc,mul_comm d (fastRatio l d),fast_right hd]
  exact sub_eq_zero.mp he

theorem force_two (hn : 3*(sqr y+sqr t) ≠ 0) (h₀ : raw N h k 0 = 0)
    (hs : residue N h k (quad y t 1 (-1) h k) = 0) :
    raw N h k 2 = forceB (sqr y) (sqr t) (h+k)*raw N h k 1 := by
  rw [second_expand,collect,h₀] at hs
  apply rate_read hn
  apply neg_eq_zero.mp
  exact Eq.trans (by ring) hs

theorem force_three {beta : F} (hn : cub t-cub y ≠ 0) (h₀ : raw N h k 0 = 0)
    (h₂ : raw N h k 2 = beta*raw N h k 1)
    (hs : residue N h k (skew y t 1 (-1) h k) = 0) :
    raw N h k 3 =
      forceC (cub y) (cub t) (h+k) (h*k) beta*raw N h k 1 := by
  rw [third_expand,collect,h₀,h₂] at hs
  apply rate_read hn
  exact Eq.trans (by ring) hs

theorem force_four {beta gamma : F} (hn : l4 (sqr y) (sqr t) ≠ 0)
    (h₀ : raw N h k 0 = 0) (h₂ : raw N h k 2 = beta*raw N h k 1)
    (h₃ : raw N h k 3 = gamma*raw N h k 1)
    (hs : residue N h k (quart y t 1 (-1) h k) = 0) :
    raw N h k 4 =
      forceD (sqr y) (sqr t) (h+k) (h*k) beta gamma*raw N h k 1 := by
  rw [fourth_expand,collect,h₀,h₂,h₃] at hs
  apply rate_read hn
  exact Eq.trans (by ring) hs

theorem rates_read {z : Fin 4} (m : Duo 1 (-1) h k N)
    (he : (core z 1 (-1) h k N).Silent) : (rise z h k).Exact N h k := by
  obtain ⟨hy,ht,ay,at',_⟩ := pair_rows z
  have hs := duo_tests hy ht he
  have h₀ := (lead_moment m hs).1
  obtain ⟨a,b,c⟩ := centered_lenses ay at' m hs (duo_final hy ht he)
  obtain ⟨d₂,d₃,d₄⟩ := divisors z
  have h₂ := force_two d₂ h₀ ((narrow_quad _ _ _ _ _ _ _).zero a)
  have h₃ := force_three d₃ h₀ h₂ ((narrow_skew _ _ _ _ _ _ _).zero b)
  have h₄ := force_four d₄ h₀ h₂ h₃ ((narrow_quart _ _ _ _ _ _ _).zero c)
  exact ⟨h₀,h₂,h₃,h₄⟩

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
