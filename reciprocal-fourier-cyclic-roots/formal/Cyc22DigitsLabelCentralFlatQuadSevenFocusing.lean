module

public import Cyc22DigitsLabelCentralFlatQuadSevenMeasure

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

open Unwind

variable {q : C22ProjectiveRoot} {y : Quartet}

/-- Quartet written in order with its distinguished coordinate first. -/
abbrev entries (p : Four ℤ) : Row ℤ := ![p.1,p.2 0,p.2 1,p.2 2]

/-- The columns are scaled by the *same* calibrated turn. -/
abbrev lens (q : C22ProjectiveRoot) (y : Quartet) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => Unwind.turn q ^ j.val * (entries (reader y j) i : ℂ)

theorem point_price (q : C22ProjectiveRoot) (p : Four ℤ) (y : Quartet) (s : F) :
    priceAt q 1 (lineRow y p s) =
      ∑ i : Fin 4, capWave q (s*slots y i) * (entries p i : ℂ) := by
  have hs (z : F) : priceAt q 1 (spot z) = capWave q z := by
    rw [priceAt,pair_spot,one_mul]
  simp only [lineRow,map_add,price_multiple,hs,Fin.sum_univ_four]
  change (p.1 : ℂ) * capWave q (s*y.1) + (p.2 0 : ℂ) * capWave q (s*y.2 0) +
    (p.2 1 : ℂ) * capWave q (s*y.2 1) + (p.2 2 : ℂ) * capWave q (s*y.2 2) =
    capWave q (s*y.1) * (p.1 : ℂ) + capWave q (s*y.2 0) * (p.2 0 : ℂ) +
    capWave q (s*y.2 1) * (p.2 1 : ℂ) + capWave q (s*y.2 2) * (p.2 2 : ℂ)
  ring

theorem lens_price (q : C22ProjectiveRoot) (hy : Separated y)
    (x : Row F) (i j : Fin 4) :
    priceAt q 1 (focus y (reader y j) j.val (x i)) =
      (patch q x (slots y) * lens q y) i j := by
  have hj := j.isLt
  rw [focus,peelN_price q (reader_order hy j (x i)) (by omega),point_price,
    Finset.mul_sum,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [patch_get,lens,Matrix.of_apply]
  ring

/-- Only powers through 3+6=9 occur before division. -/
abbrev fraction (y : Quartet) (j : Fin 4) (n : ℕ) : F :=
  measure4 y (reader y j) (j.val+n) / ((j.val+n).factorial : F)

/-- Local polynomial packet with powers shifted by the column index. -/
abbrev localEntry (s : F) (y : Quartet) (j : Fin 4) :=
  packet (fun n => fraction y j n * s^(j.val+n))

/-- Matrix of local polynomial packets at the row residues. -/
abbrev localGrid (x : Row F) (y : Quartet) : Matrix (Fin 4) (Fin 4) Series :=
  Matrix.of (fun i j => localEntry (x i) y j)

theorem lens_read (q : C22ProjectiveRoot) (hy : Separated y)
    (x : Row F) (i j : Fin 4) :
    Enc q ((patch q x (slots y) * lens q y) i j) (localGrid x y i j) := by
  refine ⟨focus y (reader y j) j.val (x i),lens_price q hy x i j,?_⟩
  intro n hn
  have hj := j.isLt
  rw [focus,peelN_jet q (reader_order hy j (x i)) (by omega : j.val+n < 10),
    line_jet,localGrid,Matrix.of_apply,localEntry,packet_get _ hn,fraction]

theorem lens_det (q : C22ProjectiveRoot) (hy : Separated y) (x : Row F) :
    Enc q ((patch q x (slots y)).det * (lens q y).det) (localGrid x y).det := by
  rw [← Matrix.det_mul]
  exact Enc.det (lens_read q hy x)

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
