module

import Cyc22DigitsLabelCentralFlatQuadUnwind
public import Cyc22PaleySevenFivePrice

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

open CentralFold CentralFold.TripleJets

theorem point_rep (q : C22ProjectiveRoot) (g t : F) :
    Represents q g (chi q g t) (point t) := by
  refine ⟨spot (g*t),?_,?_⟩
  · rw [priceAt,pair_spot,one_mul,chi]
  intro n _
  rw [sample,pair_spot,mul_pow,point_read]

theorem totals_rep (q : C22ProjectiveRoot) (g : F) (R : Keys) (j : F) :
    Represents q g (traceAt q g R j) (totals (powers R) j) := by
  refine ⟨∑ x ∈ R, spot (g*(j*x)),?_,?_⟩
  · rw [priceAt,map_sum]
    simp only [traceAt,pair_spot,one_mul,chi]
  intro n _
  rw [sample,map_sum,totals_read,powers,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pair_spot,mul_pow,mul_pow]

variable {q : C22ProjectiveRoot} {g : F}

/-- Representation of each complex filter coefficient by its corresponding pulse. -/
structure Drives (q : C22ProjectiveRoot) (g : F) (p : FiveFilter ℂ)
    (d : FiveFilter Pulse) : Prop where
  lead : Represents q g p.n0 d.n0
  n1 : Represents q g p.n1 d.n1
  n2 : Represents q g p.n2 d.n2
  n3 : Represents q g p.n3 d.n3
  n4 : Represents q g p.n4 d.n4
  n5 : Represents q g p.n5 d.n5

theorem board_rep (q : C22ProjectiveRoot) (g : F) (R : Keys) :
    Drives q g (board q g R) (winding (powers R)) := by
  have h : Represents q g 2 (point 0 + point 0) := by
    simpa only [chi_zero,one_add_one_eq_two] using (point_rep q g 0).add (point_rep q g 0)
  have ha := totals_rep q g R 1
  have hb := totals_rep q g R (-1)
  have he := point_rep q g (powers R 1)
  rw [moment_one] at he
  unfold winding
  rw [moment_one]
  exact ⟨h,h.mul ha,(ha.mul ha).sub (totals_rep _ _ _ _),
    he.mul ((hb.mul hb).sub (totals_rep _ _ _ _)),(h.mul he).mul hb,h.mul he⟩

theorem Drives.recur {p : FiveFilter ℂ} {d : FiveFilter Pulse}
    {a b c e f k : ℂ} {a' b' c' e' f' k' : Pulse} (w : Drives q g p d)
    (u : Represents q g a a') (v : Represents q g b b') (r : Represents q g c c')
    (s : Represents q g e e') (t : Represents q g f f') (j : Represents q g k k') :
    Represents q g (recur5 p a b c e f k) (recur5 d a' b' c' e' f' k') :=
  (((((w.lead.mul j).sub (w.n1.mul t)).add (w.n2.mul s)).sub
    (w.n3.mul r)).add (w.n4.mul v)).sub (w.n5.mul u)

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
