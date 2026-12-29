module

public import Cyc22DigitsLabelCentralFlatQuadPulse
import Mathlib.Data.Finset.BooleanAlgebra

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

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

variable {u k : F} {τ : ℂ} {b c : Bool} {U V : Shore} {N : Keys}

variable {l m : Four ℤ} {δ ν : F} {α β : ℂ}

theorem fuse_majority (q : C22ProjectiveRoot) (hn : h ≠ k) (r : F) (ha : a ≠ 0)
    (ht : Separated t) {j : ℕ} (hh : Fuse t y l m j) :
    live (voidA q h k (corner4 q h k r a t y l m) (shift4 r a t)
      (crossWord q (shift4 r a t) l m (k-h))) = (positions (shift4 r a y))ᶜ := by
  ext x
  rw [live_mem,Finset.mem_compl]
  apply not_congr
  rw [← fuse_off q hn r ha ht hh x,← void_value,mul_eq_zero,or_iff_left (capWave_ne _ _)]

theorem fuse_read (q : C22ProjectiveRoot) (b c : Bool) (hn : h ≠ k) (r : F)
    (ha : a ≠ 0) (ht : Separated t) (hy : Separated y) {j : ℕ} (hh : Fuse t y l m j) :
    lineBin q (pairedRow b (positions (shift4 r a y)) (positions (shift4 r a t)),
      pinR c h k) = (j,0) := by
  have hc := four_sites (shift_clean r ha hy)
  have hx := shift_clean r ha ht
  rw [(void_read b c hn hc hx (fuse_word q hn r ha ht hh)).2.2]
  apply Prod.ext
  · let z := crossWord q (shift4 r a t) l m (k-h)
    have hp : (live (plain4B q h (shift4 r a t) z)).card = weight4 z := live_count q h hx z
    have hd := sub_ne_zero.mpr hn.symm
    have hw : weight4 z = used4 l m := cross_used hx hd (shifted_gap q r ha hh.1 hd)
    change 11 - ((live (voidA q h k (corner4 q h k r a t y l m) (shift4 r a t) z)).card +
      (live (plain4B q h (shift4 r a t) z)).card) = j
    rw [hp,hw]
    unfold z
    rw [fuse_majority q hn r ha ht hh,Finset.card_compl,ZMod.card,hc]
    have hm := hh.2.2.2
    omega
  exact fuse_second q hn r ha ht hh

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
