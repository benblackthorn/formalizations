module

public import Cyc22PaleyEightNoSpareCofactors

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

namespace FiveCut

variable {q : C22ProjectiveRoot} {Y : Keys} {t : Quartet}
    {m : CentralFold.TripleJets.Labels} {d : F}

/-- Total of the three fixed entries in a bordered row. -/
abbrev center3 (m : CentralFold.TripleJets.Labels) := m 0 + m 1 + m 2
/-- Displacement plus the mean of the opposite quartet. -/
abbrev argument (t : Quartet) (d : F) := d + mean (slots (opposite t))
/-- Exponential modulation of the balanced polynomial for the appended row. -/
abbrev polyAt (t : Quartet) (m : CentralFold.TripleJets.Labels) (h x : F) :=
  exponential (h*x) * balanced (opposite t) (border m x)

theorem transfer (q : C22ProjectiveRoot) (m : CentralFold.TripleJets.Labels) (ht : Separated t)
    (d x : F) :
    Enc q ((capWave q (d*x) * (patch q (border m x) (-slots t)).det)
      * fee q (opposite t) (center3 m)) (polyAt t m (argument t d) x) := by
  have k : mass (border m x) = center3 m + x := by
    rw [mass,Fin.sum_univ_four]; rfl
  rw [← opposite_slots,center_patch,fee]
  have j := balanced_read q (opposite_ok ht) (border m x)
  have u := (Enc.wave q (argument t d*x)).mul j
  have f : capWave q (argument t d*x) =
      capWave q (d*x) * (capWave q (mass (border m x)*mean (slots (opposite t))) *
        capWave q (-(center3 m*mean (slots (opposite t))))) := by
    rw [← capWave_add,← capWave_add,k]
    congr 1
    unfold argument
    ring
  rw [f] at u
  convert u using 1
  ring

theorem vanish_poly (e : matrixZero q Y m t d) (ht : Separated t) {n : ℕ}
    (hn : n ≤ 6) :
    (∑ x ∈ Y, (polyAt t m (argument t d) x).coeff n) = 0 := by
  have a := Enc.sum Y (fun x =>
    (capWave q (d*x) * (patch q (border m x) (-slots t)).det)
      * fee q (opposite t) (center3 m)) (polyAt t m (argument t d))
    (fun x _ => transfer q m ht d x)
  unfold matrixZero at e
  rw [← Finset.sum_mul,e,zero_mul] at a
  rw [← Polynomial.finsetSum_coeff]
  exact a.annul rfl hn

end FiveCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
