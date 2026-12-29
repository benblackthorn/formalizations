module

public import Cyc22DigitsLabelCentralFlatQuadSevenCenters
public import Mathlib.LinearAlgebra.Vandermonde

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

theorem rows_phase (q : C22ProjectiveRoot) (x : Row F) (b : F) :
    (∏ i : Fin 4, capWave q (x i*b)) = capWave q (mass x*b) := by
  rw [mass,Fin.sum_univ_four,Fin.prod_univ_four]
  simp only [add_mul,capWave_add]

theorem center_patch (q : C22ProjectiveRoot) (x y : Row F) :
    (patch q x y).det = capWave q (mass x*mean y) *
      (patch q (centered x) (centered y)).det := by
  let r (i : Fin 4) := capWave q (x i*mean y)
  let s (j : Fin 4) := capWave q (centered y j*mean x)
  let B := patch q (centered x) (centered y)
  let M := Matrix.of fun i j => s j * B i j
  have hr : (∏ i, r i) = capWave q (mass x*mean y) := rows_phase q x _
  have hs : (∏ j, s j) = 1 := by
    dsimp only [s]
    rw [rows_phase,centered_mass,zero_mul,capWave_zero]
  have he : patch q x y = Matrix.of fun i j => r i * M i j := by
    apply Matrix.ext
    intro i j
    change capWave q (x i*y j) = capWave q (x i*mean y) *
      (capWave q (centered y j*mean x) * capWave q (centered x i*centered y j))
    rw [← capWave_add,← capWave_add]
    apply congrArg (capWave q)
    unfold centered
    ring
  have hm : M.det = B.det := by
    rw [show M.det = (∏ j, s j) * B.det from Matrix.det_mul_row s B,hs,one_mul]
  rw [he,Matrix.det_mul_column r M,hr,hm]

/-- Orientation is by increasing *slot*, never by sorting keys. -/
abbrev vand (x : Row F) :=
  (x 1-x 0)*(x 2-x 0)*(x 3-x 0)*(x 2-x 1)*(x 3-x 1)*(x 3-x 2)

theorem vand_center (x : Row F) : vand (centered x) = vand x := by
  simp only [vand,centered,sub_sub_sub_cancel_right]

theorem vand_det (x : Row F) : (Matrix.vandermonde x).det = vand x := by
  rw [Matrix.det_vandermonde,Fin.prod_univ_four,
    show Finset.Ioi (0 : Fin 4) = {1,2,3} by decide,
    show Finset.Ioi (1 : Fin 4) = {2,3} by decide,
    show Finset.Ioi (2 : Fin 4) = {3} by decide,
    show Finset.Ioi (3 : Fin 4) = ∅ by decide]
  simp only [Finset.prod_insert (by decide : (1:Fin 4) ∉ ({2,3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (2:Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.prod_singleton,Finset.prod_empty,vand]
  ring

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
