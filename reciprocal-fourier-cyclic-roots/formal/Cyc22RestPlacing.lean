module

public import Cyc22RestRigid

/-! Place both parities at their original CRT labels. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Parity choice and two translation and nonzero scale pairs. -/
abbrev Parameters := Bool × F × Fˣ × F × Fˣ

/-- Row mask placing the smaller and larger seed blocks in either order. -/
@[expose] def rowSet (b : Bool) (y m : F) : Shore :=
  if b then make (copy y m less) (copy y m more) else make (copy y m more) (copy y m less)

/-- Column mask using opposite scales about a common center. -/
@[expose] def colSet (k l : F) : Shore := make (copy k l plus) (copy k (-l) plus)

/-- Seed masks obtained from a complete parameter tuple. -/
@[expose] def encode (s : Parameters) : Masks :=
  (rowSet s.1 s.2.1 s.2.2.1, colSet s.2.2.2.1 s.2.2.2.2)

theorem row_order (b : Bool) (y m : F) :
    (keys (rowSet b y m) 0 = copy y m more ∧ keys (rowSet b y m) 1 = copy y m less) ∨
    (keys (rowSet b y m) 1 = copy y m more ∧ keys (rowSet b y m) 0 = copy y m less) := by
  cases b
  · exact Or.inl ⟨make_zero _ _, make_one _ _⟩
  · exact Or.inr ⟨make_one _ _, make_zero _ _⟩

theorem rows_size (b : Bool) (y : F) {m : F} (hm : m ≠ 0) :
    (rowSet b y m).card = 9 ∧ majority (rowSet b y m) = 6 ∧
    doubles (rowSet b y m) = 3 := by
  rw [← key_total, ← key_majority, ← key_inter]
  rcases row_order b y m with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hx, hy, row_meet, copy_card more y hm, copy_card less y hm, more_size, less_size]
    decide
  · rw [hx, hy, Finset.inter_comm, row_meet, copy_card more y hm,
      copy_card less y hm, more_size, less_size]
    decide

theorem cols_size (k : F) {l : F} (hl : l ≠ 0) :
    (colSet k l).card = 10 ∧ majority (colSet k l) = 5 ∧ doubles (colSet k l) = 2 := by
  rw [← key_total, ← key_majority, ← key_inter]
  unfold colSet
  rw [make_zero, make_one, col_meet k hl, copy_card plus k hl,
    copy_card plus k (neg_ne_zero.mpr hl), copy_card doubled k hl, plus_size, double_size]
  decide

theorem member (q : C22ProjectiveRoot) (s : Parameters) : encode s ∈ remainder q := by
  obtain ⟨b, y, m, k, l⟩ := s
  have hm : (m : F) ≠ 0 := Units.ne_zero m
  have hl : (l : F) ≠ 0 := Units.ne_zero l
  obtain ⟨hu, ha, hh⟩ := rows_size b y hm
  obtain ⟨hv, hb, hd⟩ := cols_size k hl
  change (rowSet b y (m : F), colSet k (l : F)) ∈ remainder q
  refine back hu hv ?_ ha hd ?_
  · change majority (rowSet b y (m : F)) + doubles (colSet k (l : F)) ≤
      (colSet k (l : F)).card ∧ doubles (rowSet b y (m : F)) +
        majority (colSet k (l : F)) ≤ (colSet k (l : F)).card
    rw [ha, hd, hh, hb, hv]
    decide
  · exact original_loss q hm hl (row_order b y _) (make_zero _ _) (make_one _ _)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed
