module

public import Cyc22DigitsLabelCentralFlatQuadPressure
import Mathlib.Algebra.BigOperators.Ring.Finset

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

theorem scalar_volume (M : Grid3 ℂ) (c : ℂ) :
    volume (fun i j => c * M i j) = c^3 * volume M := by
  unfold volume br
  ring

/-- Change the two labelled column anchors to u,v, offset w
and slope d. On the row side use the same d and any translation
r. It is a single price factor on the entire projected array. -/
theorem change_entry (q : C22ProjectiveRoot) (u v w r : F) (hd : d ≠ 0) (N : Keys)
    (y t : Quartet) (l m : Four ℤ) :
    borderEntry q u v N (shift4 r d y) (shift4 r d t) l m =
      capWave q ((v-u)*r) *
      borderEntry q (changeKey w d u) (changeKey w d v) (changeKeys w d N) y t l m := by
  rw [borderEntry,borderEntry]
  rw [← Equiv.sum_comp (changeEquiv w hd) (fun s =>
    dye (changeKeys w d N) s * evaluate4 q t l (changeKey w d v-s) *
      evaluate4 q y m (s-changeKey w d u)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he (x z : F) : changeKey w d x - changeKey w d z = d*(x-z) := by
    unfold changeKey
    ring
  have hf : capWave q ((v-u)*r) =
      capWave q ((v-s)*r)*capWave q ((s-u)*r) := by
    rw [← capWave_add,show (v-u)*r = (v-s)*r+(s-u)*r by ring]
  rw [show (changeEquiv w hd) s = changeKey w d s by rfl,he,he,
    shifted_eval,shifted_eval,hf]
  simp only [dye,pigment w hd]
  ring

theorem change_pressure {w : F} (hd : d ≠ 0) (r : F)
    (hp : NoPressure q (changeKey w d u) (changeKey w d v) (changeKeys w d N) y t) :
    NoPressure q u v N (shift4 r d y) (shift4 r d t) := by
  intro L M hl hm
  have he : pressure q u v N (shift4 r d y) (shift4 r d t) L M =
      fun i j => capWave q ((v-u)*r) *
        pressure q (changeKey w d u) (changeKey w d v) (changeKeys w d N) y t L M i j :=
    funext fun i => funext fun j => change_entry q u v w r hd N y t (L i) (M j)
  rw [he,scalar_volume,hp hl hm,mul_zero]

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
