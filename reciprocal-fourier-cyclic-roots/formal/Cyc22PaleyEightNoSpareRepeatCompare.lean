module

import Cyc22DigitsLabelCentralFlatQuadSevenAlong
public import Cyc22PaleyEightNoSpareRepeatBorder

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace Repeated

open FiveCut FourCut

variable {q : C22ProjectiveRoot} {X C D : Keys} {A B : Signal}
  {t : Quartet} {m : CentralFold.TripleJets.Labels}

theorem encode_paid (q : C22ProjectiveRoot) (E : Keys)
    (m : CentralFold.TripleJets.Labels) (ht : Separated t)
    (d : F) :
    Enc q (paid q E m t d * fee q (opposite t) (center3 m))
      (∑ x ∈ E, polyAt t m (argument t d) x) := by
  have a := Enc.sum E (fun x =>
    (capWave q (d*x) * appendDet q m t x) *
      fee q (opposite t) (center3 m)) (polyAt t m (argument t d))
    (fun x _ => transfer q m ht d x)
  rw [← Finset.sum_mul] at a
  exact a

/-- A signed difference, not two separate zero sums. -/
abbrev gap (t : Quartet) (m : CentralFold.TripleJets.Labels) (n : ℕ) (x : F) :=
  (polyAt t m (argument t 1) x).coeff n -
    (polyAt t m (argument t (-1)) x).coeff n

/-- Vanishing of the gap sums in orders zero through four. -/
abbrev EqualPrices (E : Keys) (m : CentralFold.TripleJets.Labels) (t : Quartet) :=
  ∀ n : ℕ, n ≤ 4 → (∑ x ∈ E, gap t m n x) = 0

theorem Fixed.prices (f : Fixed q X C D A B) (i : Sites m = holes C D)
    (ht : Separated t) (u : positions t ⊆ Xᶜ) : EqualPrices (outer C D) m t := by
  have a := encode_paid q (outer C D) m ht 1
  have b := encode_paid q (outer C D) m ht (-1)
  rw [f.tagged i u] at a
  intro n hn
  have e := a.compare b (show n ≤ 6 by omega)
  rw [Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff] at e
  unfold gap
  rw [Finset.sum_sub_distrib,e,sub_self]

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
