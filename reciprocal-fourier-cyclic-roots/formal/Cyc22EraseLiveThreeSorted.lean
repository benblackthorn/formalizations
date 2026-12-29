module

public import Cyc22EraseLiveThreeSchedule

public section

/- The dyad test takes a genuine exclusive row mask. Sort just its
   three or four keys after excluding the shared and omitted ones. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
open scoped BigOperators Classical
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem narrow_row {M : Finset Axis} (size : M.card=3 ∨ M.card=4)
    (nz : 0 ∉ M) (no : 1 ∉ M) : NarrowRow M := by
  have high (a : Axis) (ha : a ∈ M) : 1 < a.val := by
    have k : ∀ x : Axis, x ≠ 0 → x ≠ 1 → 1 < x.val := by decide
    exact k a (fun e => nz (e ▸ ha)) (fun e => no (e ▸ ha))
  rcases size with sz|sz
  · obtain ⟨⟨a,b,c⟩,_,ord,e⟩ := Order.increasing_three M sz
    have u := high a (by rw [e]; simp [Triple.triple])
    rw [e]
    exact (groups a u b ord.1).1 c ord.2
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < M.card by rw [sz]; decide)
  have ck := Finset.card_erase_add_one hx
  obtain ⟨⟨a,b,c⟩,_,ord,e⟩ := Order.increasing_three (M.erase x) (Nat.succ.inj (ck.trans sz))
  change a.val < b.val ∧ b.val < c.val at ord
  change M.erase x = {a,b,c} at e
  have ea : a ∈ M.erase x := by rw [e]; simp
  have eb : b ∈ M.erase x := by rw [e]; simp
  have ec : c ∈ M.erase x := by rw [e]; simp
  have ax := Order.keys (Finset.mem_erase.mp ea).1
  have bx := Order.keys (Finset.mem_erase.mp eb).1
  have cx := Order.keys (Finset.mem_erase.mp ec).1
  have u := high a (Finset.mem_erase.mp ea).2
  have px := high x hx
  have f : M = {x,a,b,c} := by
    rw [← Finset.insert_erase hx,e]
  rw [f]
  by_cases j : x.val < a.val
  · exact (groups x px a j).2 b c ord.1 ord.2
  have ja : a.val < x.val := lt_of_le_of_ne (Nat.le_of_not_lt j) ax
  by_cases k : x.val < b.val
  · rw [show ({x,a,b,c} : Finset Axis) = {a,x,b,c} by
      ext y; simp [or_left_comm]]
    exact (groups a u x ja).2 b c k ord.2
  have kb : b.val < x.val := lt_of_le_of_ne (Nat.le_of_not_lt k) bx
  by_cases l : x.val < c.val
  · rw [show ({x,a,b,c} : Finset Axis) = {a,b,x,c} by
      ext y; simp [or_left_comm]]
    exact (groups a u b ord.1).2 x c kb l
  rw [show ({x,a,b,c} : Finset Axis) = {a,b,c,x} by
    ext y; simp [or_left_comm,or_comm]]
  exact (groups a u b ord.1).2 c x ord.2 (lt_of_le_of_ne (Nat.le_of_not_lt l) cx)

theorem narrow_left {M : Finset Axis} {t s : Triad} (st : Separate t) (ss : Separate s)
    (over : (Triple.triple t ∩ Triple.triple s).card ≤ 1)
    (z : Checked M t s) (h : NarrowRow M) :
    M=Half.plus ∨ M=Half.minus ∨ M=symmetric := by
  obtain ⟨a,b⟩ := row_read M
  have zero := z.sixth
  rw [a] at zero
  have e : (-2:Axis) ≠ 0 := by decide
  rcases h ((mul_eq_zero.mp zero).resolve_left e) with ⟨_,w⟩|⟨n,o⟩
  · exact w
  exact (nonzero_drift st ss over z (by rw [b]; exact mul_ne_zero e n) o).elim

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
end
