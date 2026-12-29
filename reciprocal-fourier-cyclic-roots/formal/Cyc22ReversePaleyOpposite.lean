module

public import Cyc22ReversePaleySame

/-! The opposite-sign boxes have cardinalities two and three in the original order. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

theorem box_opp_card {a b : F} (hab : a ≠ b) {n : ℤ} (hn : n = 1 ∨ n = -1) :
    (box a b n (-n)).card = if word b a = n then 2 else 3 := by
  have hd : Disjoint (box a b n n) (box a b n (-n)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have ha := (box_mem.mp hx).2
    have hb := (box_mem.mp hy).2
    omega
  have he : box a b n n ∪ box a b n (-n) = (fibre a n).erase b := by
    ext x
    rw [Finset.mem_union,box_mem,box_mem,Finset.mem_erase,mem_fibre]
    constructor
    · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩) <;> refine ⟨?_,ha⟩ <;>
        intro hx <;> have hz := word_zero.mpr hx <;> omega
    rintro ⟨hx,ha⟩
    have hb := word_unit hx
    have hj : word x b = n ∨ word x b = -n := by omega
    exact hj.imp (fun j => ⟨ha,j⟩) (fun j => ⟨ha,j⟩)
  have hc := congrArg Finset.card he
  rw [Finset.card_union_of_disjoint hd,box_eq_card hab hn] at hc
  by_cases hb : word b a = n
  · rw [Finset.card_erase_of_mem (mem_fibre.mpr hb),fibre_card a hn] at hc
    rw [ite_eq_left hb]
    omega
  rw [Finset.erase_eq_of_notMem (mt mem_fibre.mp hb),fibre_card a hn] at hc
  rw [ite_eq_right hb]
  omega

theorem column_limit {a b : F} (hab : a ≠ b) {n l : ℤ}
    (hn : n = 1 ∨ n = -1) (hl : l = 1 ∨ l = -1) : (box a b n l).card ≤ 3 := by
  rcases (show l = n ∨ l = -n by omega) with rfl | rfl
  · rw [box_eq_card hab hn]
    omega
  rw [box_opp_card hab hn]
  split <;> omega

/-- Joint fibre with the two opposite prescribed digit values. -/
abbrev third (a b : F) : Keys := box a b (word a b) (-word a b)

theorem third_card {a b : F} (hab : a ≠ b) : (third a b).card = 3 := by
  have h := word_unit hab
  have hj : word b a ≠ word a b := by rw [flip a b]; omega
  rw [third,box_opp_card hab h,ite_eq_right hj]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
