module

import Cyc22PaleySixFieldLabels
public import Cyc22PaleySevenFourPhysical

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence renaming FourRow → Tag

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

theorem rows_stats (r : Tag) :
    (rows r).card = 7 ∧ majority (rows r) = 4 ∧ doubles (rows r) = 0 := by
  rcases r with ⟨k,i,b⟩
  have hg := arc_total k (four_ray_ne i)
  have ha := Finset.card_union_add_card_inter (outer k (fourRay i))
    (SixField.inner k (fourRay i))
  rw [hg,outer_card,inner_card] at ha
  have ho : (outer k (fourRay i) ∩ SixField.inner k (fourRay i)).card = 0 := by omega
  rw [← key_majority,← key_inter]
  cases b <;> simp only [rows,chooseSide,pack_even,pack_odd,pack_size,
    outer_card,inner_card,Finset.inter_comm (SixField.inner k (fourRay i)),ho] <;> decide

theorem cols_stats (s : Tag) :
    (cols s).card = 8 ∧ majority (cols s) = 6 ∧ doubles (cols s) = 2 := by
  rcases s with ⟨z,i,b⟩
  have hu := inside z (fourRay i)
  rw [← key_majority,← key_inter]
  cases b <;> simp only [cols,chooseSide,pack_even,pack_odd,pack_size,
    Finset.inter_eq_left.mpr hu,Finset.inter_eq_right.mpr hu,wide_card,short_size] <;> decide

theorem pair_fit (r s : Tag) : Fits (rows r,cols s) := by
  obtain ⟨_,ha,hb⟩ := rows_stats r
  obtain ⟨hc,hd,he⟩ := cols_stats s
  change majority (rows r) + doubles (cols s) ≤ (cols s).card ∧
    doubles (rows r) + majority (cols s) ≤ (cols s).card
  omega

theorem rows_inj : Function.Injective rows := by
  rintro ⟨w,i,b⟩ ⟨z,j,c⟩ h
  have he := congrArg (fun V => keys V 0) h
  have ho := congrArg (fun V => keys V 1) h
  cases b <;> cases c <;> simp only [rows,chooseSide,pack_even,pack_odd] at he ho
  · obtain ⟨hw,hi⟩ := inner_unique ho
    rw [hw,hi]
  · have hk := congrArg Finset.card he
    rw [outer_card,inner_card] at hk
    exact ((by decide : (4:ℕ) ≠ 3) hk).elim
  · have hk := congrArg Finset.card he
    rw [inner_card,outer_card] at hk
    exact ((by decide : (3:ℕ) ≠ 4) hk).elim
  · obtain ⟨hw,hi⟩ := inner_unique he
    rw [hw,hi]

theorem cols_inj : Function.Injective cols := by
  rintro ⟨w,i,b⟩ ⟨z,j,c⟩ h
  have he := congrArg (fun V => keys V 0) h
  have ho := congrArg (fun V => keys V 1) h
  cases b <;> cases c <;> simp only [cols,chooseSide,pack_even,pack_odd] at he ho
  · obtain ⟨hw,hi⟩ := four_wings_unique (z := w) (w := z) (i := i) (j := j) ho
    rw [hw,hi]
  · have hk := congrArg Finset.card he
    rw [wide_card,short_size] at hk
    exact ((by decide : (6:ℕ) ≠ 2) hk).elim
  · have hk := congrArg Finset.card he
    rw [short_size,wide_card] at hk
    exact ((by decide : (2:ℕ) ≠ 6) hk).elim
  · obtain ⟨hw,hi⟩ := four_wings_unique (z := w) (w := z) (i := i) (j := j) he
    rw [hw,hi]

theorem pair_inj : Function.Injective pair := by
  intro a b h
  exact Prod.ext (rows_inj (congrArg Prod.fst h)) (cols_inj (congrArg Prod.snd h))

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
