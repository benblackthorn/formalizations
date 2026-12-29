module

public import BHFifthFold

/-! Explicit rotation cycles and descent certificates for the normalized models. -/

public section

namespace Butson.Fifth.Orbit

open DirectionLaw DirectionLaw.Optimizer

noncomputable section

/-- Counts of cyclic orbits, in the order of the eight literal test arrangements. -/
@[expose] def modelCount : Test → ℕ
  | .aabab => 89
  | .aaabc => 85
  | .abccb => 81
  | .abbcc => 81
  | .bacea => 81
  | .bacfa => 77
  | .bcdfe => 81
  | .bcdef => 81

private def s_aabab_1 : Table := table
  (row 0 (edge (1,1) (0,1) 0) ⟨(4,3),(0,2),1,0,(0,1)⟩
         (edge (0,2) (0,2) 2) (edge (4,2) (4,2) 4))
  (row 1 (edge (2,2) (0,1) 4) (edge (3,4) (4,2) 7)
         ⟨(4,1),(1,3),6,0,(3,1)⟩ (edge (0,3) (0,2) 3))
  (row 2 (edge (3,3) (1,3) 8) (edge (2,3) (0,1) 3)
         (edge (3,2) (0,1) 2) (edge (1,4) (0,2) 4))
  (row 3 (edge (0,4) (4,2) 5) (edge (0,1) (0,1) 1)
         (edge (1,3) (1,3) 7) (edge (3,1) (4,2) 6))
  (row 4 (edge (4,4) (1,3) 10) ⟨(1,2),(4,2),3,2,(0,3)⟩
         (edge (2,4) (0,2) 5) (edge (2,1) (1,3) 9))

private theorem v_aabab_1 : Valid (model .aabab) 1 s_aabab_1 := by decide
private theorem n_aabab_1 : (leaders s_aabab_1).card = 9 := by decide

private def s_aabab_2 : Table := table
  (row 0 (edge (4,1) (0,1) 0) (edge (2,3) (2,3) 3)
         (edge (2,1) (3,3) 7) (edge (4,2) (4,2) 5))
  (row 1 (edge (1,4) (1,4) 4) ⟨(1,3),(1,2),8,1,(0,3)⟩
         (edge (1,2) (1,2) 9) ⟨(1,1),(1,4),3,1,(4,1)⟩)
  (row 2 (edge (3,3) (3,3) 6) (edge (0,4) (4,2) 6)
         ⟨(0,2),(2,3),2,2,(3,2)⟩ ⟨(3,4),(2,4),10,0,(1,3)⟩)
  (row 3 ⟨(4,4),(3,1),6,2,(0,4)⟩ (edge (0,1) (0,1) 1)
         ⟨(0,3),(3,3),5,0,(1,1)⟩ (edge (4,3) (2,4) 12))
  (row 4 (edge (3,2) (0,1) 2) ⟨(2,2),(4,2),4,0,(1,4)⟩
         (edge (2,4) (2,4) 11) (edge (3,1) (3,1) 7))

private theorem v_aabab_2 : Valid (model .aabab) 2 s_aabab_2 := by decide
private theorem n_aabab_2 : (leaders s_aabab_2).card = 13 := by decide

private def s_aabab_3 : Table := table
  (row 0 (edge (2,3) (0,1) 0) (edge (3,2) (3,2) 3)
         (edge (2,2) (2,2) 5) (edge (3,3) (4,4) 5))
  (row 1 ⟨(1,4),(1,1),2,1,(4,3)⟩ ⟨(1,3),(1,2),1,0,(0,1)⟩
         (edge (1,2) (1,2) 2) (edge (1,1) (1,1) 3))
  (row 2 ⟨(4,2),(2,1),6,0,(0,4)⟩ ⟨(0,3),(2,2),4,2,(4,4)⟩
         (edge (4,3) (0,1) 2) (edge (0,2) (3,2) 4))
  (row 3 (edge (2,1) (2,1) 7) ⟨(2,4),(3,2),2,0,(4,3)⟩
         (edge (4,4) (4,4) 4) ⟨(4,1),(3,4),3,2,(2,3)⟩)
  (row 4 (edge (3,4) (3,4) 4) (edge (3,1) (2,1) 8)
         (edge (0,1) (0,1) 1) ⟨(0,4),(4,4),3,0,(1,1)⟩)

private theorem v_aabab_3 : Valid (model .aabab) 3 s_aabab_3 := by decide
private theorem n_aabab_3 : (leaders s_aabab_3).card = 13 := by decide

private def s_aabab_4 : Table := table
  (row 0 (edge (3,4) (0,1) 0) ⟨(1,1),(0,2),2,2,(4,3)⟩
         (edge (0,2) (0,2) 3) ⟨(3,3),(0,4),4,1,(0,3)⟩)
  (row 1 (edge (2,1) (0,2) 6) (edge (3,2) (3,2) 6)
         (edge (4,3) (0,1) 2) (edge (0,4) (0,4) 5))
  (row 2 (edge (4,2) (0,2) 5) (edge (2,3) (0,4) 7)
         (edge (1,4) (0,4) 6) (edge (4,1) (3,2) 9))
  (row 3 (edge (1,3) (0,1) 3) ⟨(2,4),(3,2),5,1,(3,4)⟩
         (edge (2,2) (0,4) 8) (edge (3,1) (0,1) 4))
  (row 4 (edge (4,4) (3,2) 8) (edge (0,3) (0,2) 4)
         (edge (0,1) (0,1) 1) (edge (1,2) (3,2) 7))

private theorem v_aabab_4 : Valid (model .aabab) 4 s_aabab_4 := by decide
private theorem n_aabab_4 : (leaders s_aabab_4).card = 9 := by decide

private theorem case_aabab : Counts (model .aabab) (modelCount .aabab) := by
  refine certify v_aabab_1 v_aabab_2 v_aabab_3 v_aabab_4 (by decide) ?_
  rw [n_aabab_1, n_aabab_2, n_aabab_3, n_aabab_4]
  rfl

private def s_aaabc_1 : Table := table
  (row 0 (edge (4,1) (0,1) 0) ⟨(3,2),(0,2),9,0,(4,1)⟩
         ⟨(3,1),(0,3),13,0,(1,4)⟩ (edge (0,1) (0,1) 1))
  (row 1 (edge (0,3) (0,3) 14) (edge (4,3) (0,1) 4)
         (edge (1,2) (0,1) 5) (edge (2,1) (0,2) 12))
  (row 2 (edge (2,4) (0,2) 11) (edge (1,4) (0,2) 13)
         (edge (1,3) (0,1) 6) (edge (0,2) (0,2) 10))
  (row 3 (edge (1,1) (0,3) 15) (edge (4,2) (0,2) 15)
         (edge (0,4) (0,1) 2) (edge (2,3) (0,1) 7))
  (row 4 (edge (3,4) (0,1) 8) (edge (2,2) (0,2) 14)
         (edge (3,3) (0,1) 3) ⟨(4,4),(4,4),15,0,(1,1)⟩)

private theorem v_aaabc_1 : Valid (model .aaabc) 1 s_aaabc_1 := by decide
private theorem n_aaabc_1 : (leaders s_aaabc_1).card = 9 := by decide

private def s_aaabc_2 : Table := table
  (row 0 (edge (1,1) (0,1) 0) ⟨(2,4),(0,2),1,0,(0,1)⟩
         ⟨(3,3),(0,3),2,0,(4,1)⟩ ⟨(4,2),(0,4),2,0,(0,2)⟩)
  (row 1 (edge (4,1) (0,1) 2) (edge (0,3) (0,3) 3)
         ⟨(2,2),(1,3),4,0,(3,1)⟩ (edge (3,4) (0,3) 5))
  (row 2 (edge (0,2) (0,2) 2) (edge (2,3) (1,3) 6)
         (edge (1,3) (1,3) 5) (edge (2,1) (0,2) 3))
  (row 3 (edge (0,4) (0,4) 3) (edge (4,4) (0,3) 7)
         (edge (3,2) (0,3) 8) (edge (1,2) (0,3) 4))
  (row 4 (edge (0,1) (0,1) 1) (edge (3,1) (0,4) 4)
         ⟨(4,3),(4,3),5,0,(1,3)⟩ (edge (1,4) (0,3) 6))

private theorem v_aaabc_2 : Valid (model .aaabc) 2 s_aaabc_2 := by decide
private theorem n_aaabc_2 : (leaders s_aaabc_2).card = 11 := by decide

private def s_aaabc_3 : Table := table
  (row 0 (edge (3,4) (0,1) 0) ⟨(1,3),(0,2),2,2,(4,3)⟩
         ⟨(2,4),(0,3),1,1,(0,1)⟩ ⟨(4,4),(0,4),2,1,(0,3)⟩)
  (row 1 (edge (4,1) (0,2) 6) ⟨(2,2),(1,2),5,0,(4,4)⟩
         (edge (3,1) (0,2) 8) (edge (0,4) (0,4) 3))
  (row 2 (edge (0,3) (0,3) 2) (edge (2,3) (1,2) 7)
         (edge (1,2) (1,2) 6) (edge (2,1) (0,3) 3))
  (row 3 (edge (1,1) (0,2) 7) (edge (0,2) (0,2) 3)
         (edge (3,2) (0,2) 4) (edge (4,3) (0,1) 2))
  (row 4 (edge (3,3) (0,2) 5) ⟨(4,2),(4,2),8,1,(2,2)⟩
         (edge (0,1) (0,1) 1) (edge (1,4) (0,4) 4))

private theorem v_aaabc_3 : Valid (model .aaabc) 3 s_aaabc_3 := by decide
private theorem n_aaabc_3 : (leaders s_aaabc_3).card = 11 := by decide

private def s_aaabc_4 : Table := table
  (row 0 (edge (3,2) (0,1) 0) ⟨(1,4),(0,2),7,1,(4,3)⟩
         ⟨(2,1),(0,3),4,0,(3,1)⟩ (edge (0,1) (0,1) 1))
  (row 1 (edge (2,3) (0,3) 8) (edge (2,2) (0,1) 5)
         (edge (1,2) (0,1) 6) (edge (3,4) (0,2) 9))
  (row 2 (edge (2,4) (0,3) 10) (edge (3,1) (0,1) 4)
         (edge (4,3) (0,3) 7) (edge (1,1) (0,3) 9))
  (row 3 (edge (4,4) (0,1) 3) (edge (4,2) (0,1) 8)
         (edge (0,3) (0,3) 5) (edge (0,2) (0,2) 8))
  (row 4 ⟨(4,1),(4,1),8,0,(0,2)⟩ (edge (1,3) (0,1) 7)
         (edge (3,3) (0,3) 6) (edge (0,4) (0,1) 2))

private theorem v_aaabc_4 : Valid (model .aaabc) 4 s_aaabc_4 := by decide
private theorem n_aaabc_4 : (leaders s_aaabc_4).card = 9 := by decide

private theorem case_aaabc : Counts (model .aaabc) (modelCount .aaabc) := by
  refine certify v_aaabc_1 v_aaabc_2 v_aaabc_3 v_aaabc_4 (by decide) ?_
  rw [n_aaabc_1, n_aaabc_2, n_aaabc_3, n_aaabc_4]
  rfl

private def s_abccb_1 : Table := table
  (row 0 (edge (4,1) (0,1) 0) ⟨(4,3),(0,2),1,0,(0,1)⟩
         ⟨(3,2),(0,3),2,1,(4,1)⟩ ⟨(4,4),(0,4),4,0,(1,1)⟩)
  (row 1 (edge (3,3) (0,2) 3) (edge (2,1) (0,2) 5)
         (edge (2,3) (0,3) 6) (edge (2,4) (0,3) 8))
  (row 2 (edge (1,1) (0,2) 4) (edge (1,2) (0,2) 6)
         (edge (3,4) (0,3) 5) (edge (1,3) (0,3) 7))
  (row 3 (edge (2,2) (0,2) 7) (edge (1,4) (0,3) 9)
         (edge (0,2) (0,2) 2) (edge (4,2) (0,3) 4))
  (row 4 (edge (0,1) (0,1) 1) (edge (0,3) (0,3) 3)
         (edge (3,1) (0,2) 8) (edge (0,4) (0,4) 5))

private theorem v_abccb_1 : Valid (model .abccb) 1 s_abccb_1 := by decide
private theorem n_abccb_1 : (leaders s_abccb_1).card = 9 := by decide

private def s_abccb_2 : Table := table
  (row 0 (edge (4,1) (0,1) 0) (edge (4,2) (0,1) 6)
         (edge (4,4) (4,4) 2) (edge (3,2) (4,4) 8))
  (row 1 ⟨(2,1),(1,1),9,0,(0,4)⟩ (edge (3,3) (0,1) 2)
         (edge (2,2) (4,4) 6) ⟨(2,4),(1,4),4,0,(2,3)⟩)
  (row 2 (edge (1,1) (1,1) 10) (edge (3,4) (4,4) 5)
         (edge (1,2) (0,1) 3) (edge (1,4) (1,4) 5))
  (row 3 (edge (2,3) (0,1) 4) (edge (1,3) (4,4) 7)
         (edge (0,1) (0,1) 1) (edge (4,3) (4,4) 4))
  (row 4 (edge (0,2) (0,1) 7) (edge (3,1) (0,1) 5)
         (edge (0,3) (4,4) 3) ⟨(0,4),(4,4),1,0,(0,1)⟩)

private theorem v_abccb_2 : Valid (model .abccb) 2 s_abccb_2 := by decide
private theorem n_abccb_2 : (leaders s_abccb_2).card = 9 := by decide

private theorem v_abccb_3 : Valid (model .abccb) 3 s_abccb_2 := by decide

private theorem v_abccb_4 : Valid (model .abccb) 4 s_abccb_1 := by decide

private theorem case_abccb : Counts (model .abccb) (modelCount .abccb) := by
  refine certify v_abccb_1 v_abccb_2 v_abccb_3 v_abccb_4 (by decide) ?_
  rw [n_abccb_1, n_abccb_2]
  rfl

private def s_abbcc_1 : Table := table
  (row 0 (edge (4,2) (0,1) 0) (edge (2,1) (0,1) 5)
         ⟨(2,3),(0,3),7,1,(4,4)⟩ (edge (4,1) (0,1) 10))
  (row 1 (edge (0,1) (0,1) 1) (edge (2,4) (0,1) 8)
         (edge (0,3) (0,3) 8) (edge (2,2) (0,1) 3))
  (row 2 (edge (1,4) (0,1) 4) (edge (1,1) (0,1) 2)
         (edge (4,3) (0,3) 10) (edge (4,4) (0,1) 7))
  (row 3 ⟨(3,4),(3,1),7,0,(4,4)⟩ ⟨(3,3),(3,2),8,0,(0,3)⟩
         (edge (3,2) (3,2) 9) (edge (3,1) (3,1) 8))
  (row 4 (edge (1,2) (0,1) 9) (edge (0,4) (0,1) 11)
         (edge (1,3) (0,3) 9) (edge (0,2) (0,1) 6))

private theorem v_abbcc_1 : Valid (model .abbcc) 1 s_abbcc_1 := by decide
private theorem n_abbcc_1 : (leaders s_abbcc_1).card = 9 := by decide

private def s_abbcc_2 : Table := table
  (row 0 (edge (0,4) (0,1) 0) ⟨(1,2),(0,2),3,0,(4,3)⟩
         (edge (1,3) (1,3) 3) (edge (3,1) (0,1) 6))
  (row 1 (edge (4,3) (0,1) 3) (edge (3,4) (0,2) 5)
         ⟨(4,4),(1,3),2,0,(2,3)⟩ (edge (1,1) (0,1) 4))
  (row 2 (edge (2,4) (1,3) 5) ⟨(3,3),(2,2),4,1,(1,1)⟩
         (edge (0,1) (0,1) 1) (edge (0,3) (1,3) 4))
  (row 3 (edge (1,4) (0,1) 5) (edge (2,2) (2,2) 5)
         (edge (4,2) (2,2) 7) (edge (0,2) (0,2) 4))
  (row 4 (edge (2,1) (1,3) 6) (edge (3,2) (2,2) 6)
         (edge (2,3) (0,1) 2) (edge (4,1) (1,3) 7))

private theorem v_abbcc_2 : Valid (model .abbcc) 2 s_abbcc_2 := by decide
private theorem n_abbcc_2 : (leaders s_abbcc_2).card = 9 := by decide

private def s_abbcc_3 : Table := table
  (row 0 (edge (0,4) (0,1) 0) ⟨(2,1),(0,2),5,0,(4,2)⟩
         ⟨(3,1),(0,3),8,1,(4,1)⟩ (edge (2,2) (0,1) 6))
  (row 1 (edge (3,4) (0,1) 2) (edge (0,2) (0,2) 6)
         (edge (0,3) (0,3) 9) (edge (1,1) (0,1) 3))
  (row 2 (edge (2,4) (0,2) 10) (edge (4,2) (0,1) 5)
         ⟨(3,3),(2,3),3,1,(1,1)⟩ (edge (4,4) (0,2) 9))
  (row 3 (edge (1,3) (0,3) 10) (edge (2,3) (2,3) 4)
         (edge (4,3) (2,3) 6) (edge (0,1) (0,1) 1))
  (row 4 (edge (1,2) (0,2) 7) (edge (1,4) (0,1) 4)
         (edge (3,2) (2,3) 5) (edge (4,1) (0,2) 8))

private theorem v_abbcc_3 : Valid (model .abbcc) 3 s_abbcc_3 := by decide
private theorem n_abbcc_3 : (leaders s_abbcc_3).card = 9 := by decide

private def s_abbcc_4 : Table := table
  (row 0 (edge (4,3) (0,1) 0) (edge (1,2) (1,2) 5)
         (edge (4,1) (0,1) 5) (edge (1,4) (0,1) 10))
  (row 1 (edge (2,4) (0,1) 7) ⟨(4,2),(1,2),4,1,(2,1)⟩
         (edge (4,4) (0,1) 2) (edge (2,3) (0,1) 9))
  (row 2 (edge (1,3) (0,1) 3) (edge (0,2) (1,2) 6)
         (edge (1,1) (0,1) 8) (edge (0,3) (0,1) 6))
  (row 3 ⟨(3,4),(3,1),6,0,(0,3)⟩ ⟨(3,3),(3,2),2,0,(4,4)⟩
         (edge (3,2) (3,2) 3) (edge (3,1) (3,1) 7))
  (row 4 (edge (2,1) (0,1) 4) (edge (2,2) (1,2) 7)
         (edge (0,4) (0,1) 11) (edge (0,1) (0,1) 1))

private theorem v_abbcc_4 : Valid (model .abbcc) 4 s_abbcc_4 := by decide
private theorem n_abbcc_4 : (leaders s_abbcc_4).card = 9 := by decide

private theorem case_abbcc : Counts (model .abbcc) (modelCount .abbcc) := by
  refine certify v_abbcc_1 v_abbcc_2 v_abbcc_3 v_abbcc_4 (by decide) ?_
  rw [n_abbcc_1, n_abbcc_2, n_abbcc_3, n_abbcc_4]
  rfl

private def s_bacea_1 : Table := table
  (row 0 (edge (3,4) (0,1) 0) ⟨(4,2),(0,2),4,1,(1,4)⟩
         ⟨(2,3),(0,3),9,0,(4,2)⟩ (edge (4,3) (0,3) 15))
  (row 1 (edge (3,3) (0,3) 13) (edge (0,2) (0,2) 5)
         ⟨(1,3),(1,3),3,0,(4,4)⟩ (edge (4,4) (0,1) 3))
  (row 2 (edge (0,1) (0,1) 1) (edge (1,2) (0,2) 6)
         (edge (4,1) (0,3) 17) (edge (3,1) (0,3) 11))
  (row 3 (edge (0,3) (0,3) 10) (edge (2,2) (0,2) 7)
         (edge (2,4) (0,3) 12) (edge (1,4) (0,1) 4))
  (row 4 (edge (0,4) (0,3) 16) (edge (3,2) (0,2) 8)
         (edge (1,1) (0,3) 14) (edge (2,1) (0,1) 2))

private theorem v_bacea_1 : Valid (model .bacea) 1 s_bacea_1 := by decide
private theorem n_bacea_1 : (leaders s_bacea_1).card = 9 := by decide

private def s_bacea_2 : Table := table
  (row 0 (edge (4,2) (0,1) 0) ⟨(2,3),(0,2),3,1,(3,1)⟩
         (edge (2,2) (0,2) 6) (edge (1,1) (1,1) 2))
  (row 1 ⟨(2,4),(1,1),1,1,(0,1)⟩ (edge (3,2) (0,1) 5)
         (edge (0,2) (0,2) 4) ⟨(1,4),(1,4),4,0,(2,1)⟩)
  (row 2 (edge (3,1) (0,1) 3) (edge (1,3) (0,2) 5)
         (edge (0,3) (0,2) 7) (edge (4,3) (1,1) 7))
  (row 3 (edge (4,1) (0,1) 2) (edge (2,1) (0,1) 4)
         (edge (0,4) (1,1) 3) (edge (4,4) (1,1) 5))
  (row 4 (edge (0,1) (0,1) 1) (edge (1,2) (0,1) 6)
         (edge (3,4) (1,1) 6) (edge (3,3) (1,1) 4))

private theorem v_bacea_2 : Valid (model .bacea) 2 s_bacea_2 := by decide
private theorem n_bacea_2 : (leaders s_bacea_2).card = 9 := by decide

private def s_bacea_3 : Table := table
  (row 0 (edge (3,2) (0,1) 0) ⟨(2,2),(0,2),4,0,(4,2)⟩
         (edge (1,2) (0,2) 7) ⟨(4,4),(0,4),2,0,(1,4)⟩)
  (row 1 ⟨(1,1),(1,1),3,0,(0,4)⟩ (edge (2,3) (0,2) 6)
         (edge (4,3) (0,4) 4) (edge (0,1) (0,1) 1))
  (row 2 (edge (1,4) (0,1) 2) (edge (0,3) (0,2) 8)
         (edge (0,2) (0,2) 5) (edge (3,3) (0,4) 6))
  (row 3 (edge (4,2) (0,1) 4) (edge (4,1) (0,1) 6)
         (edge (1,3) (0,4) 5) (edge (2,4) (0,4) 7))
  (row 4 (edge (3,1) (0,1) 5) (edge (2,1) (0,1) 3)
         (edge (0,4) (0,4) 3) (edge (3,4) (0,4) 8))

private theorem v_bacea_3 : Valid (model .bacea) 3 s_bacea_3 := by decide
private theorem n_bacea_3 : (leaders s_bacea_3).card = 9 := by decide

private def s_bacea_4 : Table := table
  (row 0 (edge (4,4) (0,1) 0) (edge (3,4) (0,1) 6)
         (edge (1,3) (1,3) 5) ⟨(2,4),(0,4),9,0,(2,3)⟩)
  (row 1 (edge (3,1) (0,4) 11) ⟨(1,2),(1,2),11,0,(3,1)⟩
         ⟨(2,3),(1,3),4,1,(3,2)⟩ (edge (4,2) (0,1) 2))
  (row 2 (edge (3,2) (0,1) 4) (edge (0,2) (0,1) 7)
         (edge (3,3) (1,3) 8) (edge (4,1) (0,4) 13))
  (row 3 (edge (0,4) (0,4) 10) (edge (1,4) (0,1) 3)
         (edge (4,3) (1,3) 7) (edge (2,1) (0,1) 5))
  (row 4 (edge (1,1) (0,4) 12) (edge (0,1) (0,1) 1)
         (edge (0,3) (1,3) 6) (edge (2,2) (0,1) 8))

private theorem v_bacea_4 : Valid (model .bacea) 4 s_bacea_4 := by decide
private theorem n_bacea_4 : (leaders s_bacea_4).card = 9 := by decide

private theorem case_bacea : Counts (model .bacea) (modelCount .bacea) := by
  refine certify v_bacea_1 v_bacea_2 v_bacea_3 v_bacea_4 (by decide) ?_
  rw [n_bacea_1, n_bacea_2, n_bacea_3, n_bacea_4]
  rfl

private def s_bacfa_1 : Table := table
  (row 0 (edge (3,1) (0,1) 0) ⟨(1,2),(0,2),11,0,(3,1)⟩
         (edge (2,4) (0,1) 9) ⟨(1,4),(0,4),5,1,(4,2)⟩)
  (row 1 (edge (4,1) (0,4) 7) (edge (0,2) (0,2) 12)
         (edge (2,1) (0,1) 2) (edge (3,2) (0,4) 9))
  (row 2 (edge (0,1) (0,1) 1) (edge (4,2) (0,1) 5)
         ⟨(3,3),(2,3),8,0,(3,4)⟩ (edge (3,4) (0,1) 8))
  (row 3 (edge (0,3) (0,1) 10) (edge (1,1) (0,4) 8)
         (edge (2,3) (2,3) 9) (edge (4,3) (0,1) 7))
  (row 4 (edge (0,4) (0,4) 6) (edge (4,4) (0,1) 4)
         (edge (2,2) (0,1) 6) (edge (1,3) (0,1) 3))

private theorem v_bacfa_1 : Valid (model .bacfa) 1 s_bacfa_1 := by decide
private theorem n_bacfa_1 : (leaders s_bacfa_1).card = 9 := by decide

private def s_bacfa_2 : Table := table
  (row 0 (edge (3,3) (0,1) 0) ⟨(4,1),(0,2),11,2,(2,2)⟩
         (edge (1,4) (0,1) 12) (edge (3,1) (0,1) 4))
  (row 1 (edge (2,4) (0,2) 13) (edge (0,3) (0,1) 13)
         (edge (4,3) (0,1) 9) (edge (2,2) (0,1) 11))
  (row 2 (edge (1,1) (0,2) 14) (edge (1,3) (0,1) 10)
         (edge (3,2) (0,1) 2) (edge (0,2) (0,2) 12))
  (row 3 (edge (2,3) (0,1) 3) (edge (0,1) (0,1) 1)
         (edge (1,2) (0,1) 14) (edge (4,4) (0,1) 7))
  (row 4 (edge (2,1) (0,2) 15) (edge (0,4) (0,1) 5)
         (edge (3,4) (0,1) 8) (edge (4,2) (0,1) 6))

private theorem v_bacfa_2 : Valid (model .bacfa) 2 s_bacfa_2 := by decide
private theorem n_bacfa_2 : (leaders s_bacfa_2).card = 7 := by decide

private def s_bacfa_3 : Table := table
  (row 0 (edge (4,3) (0,1) 0) (edge (1,3) (0,1) 7)
         ⟨(2,1),(0,3),13,0,(3,1)⟩ (edge (3,3) (0,1) 4))
  (row 1 (edge (0,2) (0,1) 8) (edge (2,3) (0,1) 10)
         (edge (3,2) (0,1) 6) (edge (2,4) (0,3) 16))
  (row 2 (edge (1,4) (0,3) 17) (edge (3,4) (0,1) 2)
         (edge (1,1) (0,1) 9) (edge (4,4) (0,3) 15))
  (row 3 (edge (4,2) (0,1) 12) (edge (0,4) (0,1) 5)
         (edge (2,2) (0,1) 3) (edge (0,1) (0,1) 1))
  (row 4 (edge (3,1) (0,1) 13) (edge (1,2) (0,1) 11)
         (edge (4,1) (0,1) 14) (edge (0,3) (0,3) 14))

private theorem v_bacfa_3 : Valid (model .bacfa) 3 s_bacfa_3 := by decide
private theorem n_bacfa_3 : (leaders s_bacfa_3).card = 7 := by decide

private def s_bacfa_4 : Table := table
  (row 0 (edge (4,4) (0,1) 0) ⟨(3,4),(0,2),5,1,(4,4)⟩
         ⟨(1,3),(0,3),7,0,(2,1)⟩ (edge (2,4) (0,2) 14))
  (row 1 (edge (0,1) (0,1) 1) (edge (4,1) (0,2) 12)
         (edge (0,3) (0,3) 8) (edge (3,3) (0,1) 3))
  (row 2 (edge (0,2) (0,2) 6) ⟨(3,2),(2,2),3,0,(3,3)⟩
         (edge (4,2) (0,2) 9) (edge (1,2) (0,2) 13))
  (row 3 (edge (2,1) (0,2) 7) (edge (2,2) (2,2) 4)
         (edge (1,1) (0,1) 2) (edge (0,4) (0,2) 15))
  (row 4 (edge (4,3) (0,2) 11) (edge (3,1) (0,2) 8)
         (edge (2,3) (0,2) 10) (edge (1,4) (0,1) 4))

private theorem v_bacfa_4 : Valid (model .bacfa) 4 s_bacfa_4 := by decide
private theorem n_bacfa_4 : (leaders s_bacfa_4).card = 9 := by decide

private theorem case_bacfa : Counts (model .bacfa) (modelCount .bacfa) := by
  refine certify v_bacfa_1 v_bacfa_2 v_bacfa_3 v_bacfa_4 (by decide) ?_
  rw [n_bacfa_1, n_bacfa_2, n_bacfa_3, n_bacfa_4]
  rfl

private def s_bcdfe_1 : Table := table
  (row 0 (edge (2,1) (0,1) 0) (edge (4,1) (4,4) 6)
         ⟨(1,1),(0,3),4,1,(1,3)⟩ (edge (3,2) (0,3) 9))
  (row 1 (edge (2,3) (0,3) 11) (edge (4,2) (0,3) 7)
         (edge (4,4) (4,4) 3) ⟨(1,4),(1,4),9,0,(3,2)⟩)
  (row 2 (edge (0,1) (0,1) 1) (edge (3,3) (4,4) 9)
         (edge (0,4) (0,3) 10) (edge (0,3) (0,3) 5))
  (row 3 (edge (2,2) (4,4) 10) (edge (1,2) (0,3) 8)
         (edge (4,3) (4,4) 8) (edge (1,3) (4,4) 4))
  (row 4 (edge (3,4) (4,4) 5) (edge (2,4) (0,3) 6)
         (edge (0,2) (4,4) 7) ⟨(3,1),(4,4),2,1,(2,1)⟩)

private theorem v_bcdfe_1 : Valid (model .bcdfe) 1 s_bcdfe_1 := by decide
private theorem n_bcdfe_1 : (leaders s_bcdfe_1).card = 9 := by decide

private def s_bcdfe_2 : Table := table
  (row 0 (edge (1,1) (0,1) 0) ⟨(1,4),(0,2),1,1,(0,1)⟩
         (edge (3,1) (0,2) 7) (edge (2,4) (0,2) 5))
  (row 1 (edge (2,1) (0,1) 7) ⟨(1,2),(1,2),1,0,(0,1)⟩
         (edge (3,4) (0,1) 3) (edge (2,2) (0,2) 9))
  (row 2 (edge (3,2) (0,1) 6) (edge (0,3) (0,2) 8)
         (edge (0,2) (0,2) 2) (edge (4,1) (0,2) 4))
  (row 3 (edge (0,4) (0,2) 6) (edge (4,4) (0,1) 5)
         ⟨(4,3),(3,3),4,1,(4,1)⟩ (edge (4,2) (0,1) 2))
  (row 4 (edge (2,3) (0,2) 3) (edge (0,1) (0,1) 1)
         (edge (3,3) (3,3) 5) (edge (1,3) (0,1) 4))

private theorem v_bcdfe_2 : Valid (model .bcdfe) 2 s_bcdfe_2 := by decide
private theorem n_bcdfe_2 : (leaders s_bcdfe_2).card = 9 := by decide

private def s_bcdfe_3 : Table := table
  (row 0 (edge (3,4) (0,1) 0) (edge (2,3) (0,1) 7)
         (edge (2,2) (0,1) 4) ⟨(4,3),(0,4),5,0,(0,3)⟩)
  (row 1 (edge (0,3) (0,1) 5) (edge (4,1) (0,4) 10)
         ⟨(1,3),(1,3),8,0,(2,4)⟩ (edge (0,4) (0,4) 6))
  (row 2 (edge (0,1) (0,1) 1) (edge (4,4) (0,1) 3)
         (edge (1,1) (0,1) 6) (edge (1,4) (0,4) 7))
  (row 3 (edge (1,2) (0,4) 11) ⟨(4,2),(3,2),7,0,(2,3)⟩
         (edge (2,4) (0,4) 8) (edge (0,2) (0,1) 8))
  (row 4 (edge (3,3) (0,4) 9) (edge (3,2) (3,2) 8)
         (edge (3,1) (0,4) 12) (edge (2,1) (0,1) 2))

private theorem v_bcdfe_3 : Valid (model .bcdfe) 3 s_bcdfe_3 := by decide
private theorem n_bcdfe_3 : (leaders s_bcdfe_3).card = 9 := by decide

private def s_bcdfe_4 : Table := table
  (row 0 (edge (2,2) (0,1) 0) (edge (2,1) (0,1) 5)
         ⟨(4,2),(0,3),5,1,(2,1)⟩ ⟨(2,4),(0,4),12,1,(2,3)⟩)
  (row 1 ⟨(1,1),(1,1),4,0,(4,3)⟩ (edge (3,1) (0,3) 8)
         (edge (3,3) (0,1) 2) (edge (0,2) (0,1) 6))
  (row 2 (edge (4,3) (0,1) 4) (edge (1,4) (0,1) 7)
         (edge (3,4) (0,3) 11) (edge (0,4) (0,4) 13))
  (row 3 (edge (4,4) (0,3) 7) (edge (2,3) (0,3) 12)
         (edge (0,1) (0,1) 1) (edge (4,1) (0,3) 10))
  (row 4 (edge (1,2) (0,3) 9) (edge (3,2) (0,3) 13)
         (edge (1,3) (0,1) 3) (edge (0,3) (0,3) 6))

private theorem v_bcdfe_4 : Valid (model .bcdfe) 4 s_bcdfe_4 := by decide
private theorem n_bcdfe_4 : (leaders s_bcdfe_4).card = 9 := by decide

private theorem case_bcdfe : Counts (model .bcdfe) (modelCount .bcdfe) := by
  refine certify v_bcdfe_1 v_bcdfe_2 v_bcdfe_3 v_bcdfe_4 (by decide) ?_
  rw [n_bcdfe_1, n_bcdfe_2, n_bcdfe_3, n_bcdfe_4]
  rfl

private def s_bcdef_1 : Table := table
  (row 0 (edge (4,1) (0,1) 0) (edge (2,1) (0,1) 3)
         (edge (3,2) (3,4) 6) ⟨(1,1),(0,4),5,1,(1,3)⟩)
  (row 1 (edge (2,4) (0,4) 10) (edge (0,4) (0,4) 6)
         (edge (0,2) (0,1) 4) (edge (0,1) (0,1) 1))
  (row 2 (edge (1,4) (0,1) 2) (edge (1,2) (0,4) 7)
         (edge (1,3) (0,1) 5) (edge (4,4) (0,4) 9))
  (row 3 ⟨(3,1),(3,1),8,0,(4,1)⟩ (edge (3,4) (3,4) 5)
         (edge (2,3) (0,1) 6) ⟨(4,2),(3,4),4,1,(0,2)⟩)
  (row 4 (edge (3,3) (0,1) 7) (edge (4,3) (3,4) 8)
         (edge (0,3) (3,4) 7) (edge (2,2) (0,4) 8))

private theorem v_bcdef_1 : Valid (model .bcdef) 1 s_bcdef_1 := by decide
private theorem n_bcdef_1 : (leaders s_bcdef_1).card = 9 := by decide

private def s_bcdef_2 : Table := table
  (row 0 (edge (2,3) (0,1) 0) ⟨(1,2),(0,2),3,0,(4,2)⟩
         (edge (2,2) (0,2) 6) (edge (4,2) (0,1) 3))
  (row 1 (edge (4,1) (2,4) 6) (edge (3,1) (0,2) 8)
         (edge (2,1) (2,4) 9) (edge (0,2) (0,2) 4))
  (row 2 (edge (4,4) (2,4) 8) (edge (1,4) (0,2) 5)
         (edge (0,4) (0,1) 4) ⟨(3,4),(2,4),4,1,(0,2)⟩)
  (row 3 (edge (0,3) (0,2) 7) (edge (1,3) (2,4) 10)
         ⟨(3,3),(3,3),4,0,(0,4)⟩ (edge (3,2) (2,4) 11))
  (row 4 (edge (2,4) (2,4) 5) (edge (4,3) (0,1) 2)
         (edge (0,1) (0,1) 1) (edge (1,1) (2,4) 7))

private theorem v_bcdef_2 : Valid (model .bcdef) 2 s_bcdef_2 := by decide
private theorem n_bcdef_2 : (leaders s_bcdef_2).card = 9 := by decide

private def s_bcdef_3 : Table := table
  (row 0 (edge (2,2) (0,1) 0) (edge (3,4) (3,4) 5)
         (edge (1,1) (3,4) 8) (edge (4,2) (0,1) 3))
  (row 1 (edge (2,3) (3,4) 7) (edge (3,3) (3,3) 6)
         (edge (0,3) (3,4) 9) (edge (4,1) (3,3) 9))
  (row 2 (edge (4,4) (3,3) 11) (edge (0,4) (0,1) 4)
         (edge (0,2) (3,4) 6) (edge (1,2) (3,3) 7))
  (row 3 (edge (2,1) (3,3) 12) ⟨(3,2),(3,2),7,0,(2,3)⟩
         ⟨(3,1),(3,3),5,0,(2,2)⟩ ⟨(1,3),(3,4),4,1,(0,4)⟩)
  (row 4 (edge (2,4) (3,3) 8) (edge (4,3) (0,1) 2)
         (edge (0,1) (0,1) 1) (edge (1,4) (3,3) 10))

private theorem v_bcdef_3 : Valid (model .bcdef) 3 s_bcdef_3 := by decide
private theorem n_bcdef_3 : (leaders s_bcdef_3).card = 9 := by decide

private def s_bcdef_4 : Table := table
  (row 0 (edge (1,3) (0,1) 0) (edge (4,2) (4,2) 7)
         ⟨(1,2),(0,3),10,0,(3,1)⟩ (edge (1,1) (0,3) 13))
  (row 1 (edge (2,4) (0,3) 12) (edge (2,2) (0,3) 17)
         (edge (2,3) (0,1) 5) (edge (0,1) (0,1) 1))
  (row 2 (edge (1,4) (0,1) 2) (edge (3,2) (0,3) 16)
         (edge (4,1) (0,1) 4) (edge (0,3) (0,3) 11))
  (row 3 (edge (3,3) (4,2) 9) (edge (4,4) (0,3) 15)
         (edge (0,2) (4,2) 8) ⟨(3,4),(3,4),15,0,(4,4)⟩)
  (row 4 (edge (2,1) (0,1) 3) ⟨(4,3),(4,2),6,0,(1,3)⟩
         (edge (3,1) (4,2) 10) (edge (0,4) (0,3) 14))

private theorem v_bcdef_4 : Valid (model .bcdef) 4 s_bcdef_4 := by decide
private theorem n_bcdef_4 : (leaders s_bcdef_4).card = 9 := by decide

private theorem case_bcdef : Counts (model .bcdef) (modelCount .bcdef) := by
  refine certify v_bcdef_1 v_bcdef_2 v_bcdef_3 v_bcdef_4 (by decide) ?_
  rw [n_bcdef_1, n_bcdef_2, n_bcdef_3, n_bcdef_4]
  rfl

/-- The counts and order bounds for all eight representatives. -/
theorem checked (r : Test) : Counts (model r) (modelCount r) := by
  cases r
  · exact case_aabab
  · exact case_aaabc
  · exact case_abccb
  · exact case_abbcc
  · exact case_bacea
  · exact case_bacfa
  · exact case_bcdfe
  · exact case_bcdef

end

end Butson.Fifth.Orbit
