module

public import Cyc22DigitsLabelCentralFlatQuadIntegerEdge

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.TripleJets
  renaming product_price → fixed_character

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

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {y t : Quartet} {A B : Signal} {u v r d : F} {N : Keys}
  {l m : Four ℤ} {z : Four ℂ}

variable {x w a₀ : F} {k : Fin 5} {p : Masks} {b₀ c₀ : Bool}

theorem edge_mass (y t : Quartet) (N : Keys) :
    massAt (edgeVolume y t N) = 0 := by
  have he (y : Quartet) (i : Fin 3) (s : F) :
      massAt (edgeRow y i s) = 0 := by rw [massAt,edgeRow,map_sub,pair_spot,pair_spot,sub_self]
  simp only [edgeVolume,integralVolume,tally3,map_add,map_sub,mass_conv,edgeCell,map_sum,
    mass_multiple,he,mul_zero,Finset.sum_const_zero,add_zero,sub_zero]

theorem edge_price (q : C22ProjectiveRoot) (a : F) (y t : Quartet) (N : Keys) :
    priceAt q a (edgeVolume y t N) =
      volume (pressure q (-1) 1 N (shift4 0 a y) (shift4 0 a t) bars bars) := by
  simp only [edgeVolume,integralVolume,tally3,map_add,map_sub,fixed_character,cell_read,volume,br]
  ring

theorem edge_required (h : Tested q (shift4 0 a₀ y) (shift4 0 a₀ t) N) (ha : a₀ ≠ 0) :
    edgeVolume y t N = 0 := by
  apply (price_exact q ha (a := edgeVolume y t N) (b := 0)
    ((edge_mass y t N).trans (map_zero massAt).symm)).mp
  rw [edge_price,map_zero,h.2.2 bars_flat bars_flat]

theorem physical_edge (hd : d ≠ 0) (ha : a₀ ≠ 0) (hf : MatchFace N y t)
    (hp : display b₀ c₀ x a₀ w d N y t ∈ sectorMasks q 6) :
    edgeVolume y t N = 0 := by
  obtain ⟨hy,ht⟩ := face_clean hf
  have he := layer_rates hd (face_sign hf)
    (shift_clean x ha hy) (shift_clean x ha ht) hp (-(d*x))
  rw [chained_cloud,chained_cloud,neg_add_cancel] at he
  exact edge_required he (mul_ne_zero hd ha)

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
