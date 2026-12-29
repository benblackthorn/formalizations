module

public import Cyc22DigitsLabelCentralFlatQuadGate
import Mathlib.Data.Finset.Card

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

/-- Four residues outside the unit endpoints excluding the two endpoint cuts. -/
abbrev Outside (N : Keys) :=
  N.card = 4 ∧ -1 ∉ N ∧ 1 ∉ N ∧ N ≠ cutSet (-1) 1 ∧ N ≠ cutSet 1 (-1)

theorem anchors (hn : u ≠ v) :
    ∃ w d : F, d ≠ 0 ∧ changeKey w d (-1) = u ∧ changeKey w d 1 = v := by
  let e : F := 6*(v-u)
  refine ⟨u+e,e,mul_ne_zero (by decide : (6 : F) ≠ 0) (sub_ne_zero.mpr hn.symm),?_,?_⟩
  · unfold changeKey
    ring
  have he : 2*e = v-u := by
    rw [show 2*e = ((2 : F)*6)*(v-u) by unfold e; ring,show (2 : F)*6 = 1 by decide,one_mul]
  rw [show changeKey (u+e) e 1 = u+2*e by unfold changeKey; ring,he]
  ring

theorem pull_keys (w : F) (hd : d ≠ 0) (N : Keys) :
    ∃ K : Keys, changeKeys w d K = N := by
  let e := changeEquiv w hd
  refine ⟨N.image e.symm,?_⟩
  change (N.image e.symm).image e = N
  simp [Finset.image_image]

theorem reject_pins {w : F} {c : Bool} (hd : d ≠ 0) {K : Keys}
    (m : InBand (changeKey w d (-1)) (changeKey w d 1) (changeKeys w d K))
    (hn : (changeKeys w d K).card = 4)
    (hp : markedColumn c (changeKey w d (-1)) (changeKey w d 1)
      (changeKeys w d K) ∉ pinsC ∪ pinsR) : Outside K := by
  rw [changeKeys,Finset.card_image_of_injective _ (change_inj w hd)] at hn
  refine ⟨hn,mt (change_mem w hd).mpr m.un,mt (change_mem w hd).mpr m.vn,?_,?_⟩
  · intro he
    apply hp
    apply Finset.mem_union_left
    refine Finset.mem_image.mpr
      ⟨(c,changeKey w d (-1),changeKey w d 1),pin_mem.mpr m.apart,?_⟩
    rw [he,cut_move w hd (by decide : (-1 : F) ≠ 1)]
  intro he
  apply hp
  apply Finset.mem_union_right
  refine Finset.mem_image.mpr
    ⟨(c,changeKey w d 1,changeKey w d (-1)),pin_mem.mpr m.apart.symm,?_⟩
  rw [he,cut_move w hd (by decide : (1 : F) ≠ -1)]

theorem normalized {b₀ c₀ : Bool} {w : F} (hd : d ≠ 0)
    (hy : Separated y) (ht : Separated t)
    (hm : InBand (changeKey w d (-1)) (changeKey w d 1) (changeKeys w d N))
    (hn : (changeKeys w d N).card = 4)
    (hp : numbered b₀ c₀ y t (changeKey w d (-1)) (changeKey w d 1)
      (changeKeys w d N) ∈ bareSix q) :
    Outside N ∧ ∀ r : F, Tested q (shift4 r d y) (shift4 r d t) N := by
  obtain ⟨hs,hv⟩ := Finset.mem_filter.mp hp
  exact ⟨reject_pins (c := c₀) hd hm hn hv,fun r =>
    ⟨shift_clean r hd hy,shift_clean r hd ht,
      change_pressure hd r (numbered_pressure hy ht hm hn hs)⟩⟩

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
