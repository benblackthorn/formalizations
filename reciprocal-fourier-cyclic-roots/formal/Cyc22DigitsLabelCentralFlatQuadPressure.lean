module

public import Cyc22DigitsLabelCentralFlatQuadAnnihilate

public section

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

/-- Three rows of length three over a common coefficient type. -/
abbrev Grid3 (R : Type) := Fin 3 → Vec R
/-- Three integer test words of length four. -/
abbrev TestRows := Fin 3 → Four ℤ
/-- Zero total for each of the three test words. -/
abbrev FlatRows (L : TestRows) := ∀ i, mass4 (L i) = 0
/-- Bracket of the three matrix rows. -/
abbrev volume {R : Type} [CommRing R] (M : Grid3 R) := br (M 0) (M 1) (M 2)
/-- Matrix of pairings of rows from two three-row arrays. -/
abbrev compress (M H : Grid3 ℂ) : Grid3 ℂ := fun i j => act (M i) (H j)

theorem compress_volume (M H : Grid3 ℂ) :
    volume (compress M H) = volume M * volume H := by
  unfold volume compress br act
  ring

/-- Signed frequency sum of two shifted quartet evaluations. -/
abbrev borderEntry (q : C22ProjectiveRoot) (u v : F) (N : Keys)
    (y t : Quartet) (l m : Four ℤ) :=
  ∑ s : F, dye N s * evaluate4 q t l (v-s) * evaluate4 q y m (s-u)

/-- Three-by-three array of border entries from two families of test words. -/
abbrev pressure (q : C22ProjectiveRoot) (u v : F) (N : Keys)
    (y t : Quartet) (L M : TestRows) : Grid3 ℂ :=
  fun i j => borderEntry q u v N y t (L i) (M j)

theorem read_pressure (q : C22ProjectiveRoot) (u v : F) (N : Keys)
    (y t : Quartet) (L : TestRows) {M : TestRows} (hm : FlatRows M) :
    pressure q u v N y t L M =
      compress (fun i => probe q u v N y t (L i)) (fun j => embed3 (M j).2) := by
  funext i j
  rw [pressure,borderEntry,compress,probe,blend_action]
  exact Finset.sum_congr rfl (fun s _ =>
    congrArg (fun x => dye N s * evaluate4 q t (L i) (v-s)*x)
      (step_eval q y (s-u) (zero_lift (hm j))).symm)

/-- Vanishing pressure determinant for every pair of zero-mass test families. -/
abbrev NoPressure (q : C22ProjectiveRoot) (u v : F) (N : Keys) (y t : Quartet) :=
  ∀ {L M : TestRows}, FlatRows L → FlatRows M → volume (pressure q u v N y t L M) = 0

/-- Only necessity. No full-rank assumption is made about
either choice of integer moments. -/
theorem border_cut (hy : Separated y) (ht : Separated t) (hn : Marks u v N)
    (w : Border q u v N y t A B) : NoPressure q u v N y t := by
  intro L M hl hm
  have hz := tail_live (projected_active ht hy hn w) (projected_sum hy hn w)
  have hc : volume (fun i => probe q u v N y t (L i)) = 0 :=
    three_zero hz (zero_probe hy hn w (hl 0)) (zero_probe hy hn w (hl 1))
      (zero_probe hy hn w (hl 2))
  rw [read_pressure q u v N y t L hm,compress_volume,hc,zero_mul]

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
