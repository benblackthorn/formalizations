module

public import Cyc22ReverseMirrorFour

/-! The seven-plus-three obstruction works even when C and D overlap. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming reverse_three → three_points

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open IntegralJet

attribute [local instance] primeFact

theorem difference_zero {q : C22ProjectiveRoot} {k : F} {E D : Keys}
    {w : Signal} (h : Weight q k E rowFour D w) {a b : F} (ha : a ∈ D) (hb : b ∈ D) :
    price w (tagged q (fun e => edit k b e - edit k a e)) = 0 := by
  have e : tagged q (fun e => edit k b e - edit k a e) =
      (fun e => tagged q (edit k b) e - tagged q (edit k a) e) := by
    funext e
    exact map_sub (atInt (gap q)) _ _
  rw [e,price_sub]
  exact (congrArg₂ (· - ·) (h.edit_zero hb) (h.edit_zero ha)).trans (sub_zero _)

theorem no_four {q : C22ProjectiveRoot} {k : F} {E D : Keys}
    (hk : k ≠ 0) (he : E.card = 4) (hd : D.card = 3) :
    ¬ ∃ w : Signal, Weight q k E rowFour D w := by
  rintro ⟨w,h⟩
  obtain ⟨a,b,c,hab,hac,hbc,hD⟩ := three_points hd
  have ha : a ∈ D := by simp [hD]
  have hb : b ∈ D := by simp [hD]
  have hc : c ∈ D := by simp [hD]
  refine forbids h he (quad k a b c) ?_ (full_four he hk hab hac hbc)
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · exact h.axis_zero
  · exact h.cross_zero
  · exact difference_zero h ha hb
  exact difference_zero h ha hc

theorem no_seven {q : C22ProjectiveRoot} {U V : Shore}
    {s t u v : Fin 2} {a b : F} (hr : s ≠ t) (hc : u ≠ v) (hb : b ≠ 0)
    (z : Layout (pulled a b (keys U s)) (pulled a b (keys U t)))
    (hy : pulled a b (keys U t) = rowFour)
    (hC : (keys V u).card = 7) (hD : (keys V v).card = 3) :
    ¬ 0 < loss q (sites (U,V)) := by
  rw [quotient_chart (m := 0) hr hc hb one_ne_zero z,hy]
  apply no_four (mul_ne_zero hb one_ne_zero)
  · rw [Finset.card_compl,pulled_card 0 _ one_ne_zero,hC]
    simp [ZMod.card]
  rw [pulled_card 0 _ one_ne_zero,hD]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
