module

public import Cyc22CenteredPhysical
public import Cyc22CenteredMinor

/-!
# The actual one-overlap anchor triple and signed last minor
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Balanced

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open Centered

/-- Explicit centered frame with the column triple one, four and negative five. -/
@[expose] def frame : Frame := ⟨0,1,4,-5,1,4,-5,by decide,by decide⟩

theorem on_rows : OnRows frame base := by
  unfold OnRows
  decide

theorem on_short : OnShort frame tri := by
  intro d hd
  simpa only [tri, Finset.mem_insert, Finset.mem_singleton, frame] using hd

theorem on_long : OnLong frame tri wide := by
  intro d hd
  rw [wide] at hd
  rcases Finset.mem_union.mp hd with h | h
  · exact .inl h
  · right
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> decide

/-- The signs come from the literal minor with rows 0,1,4 and the three
short column offsets 1,4,−5, in this order. -/
theorem signed_offsets :
    evenRow frame = coin 6 1 + coin 10 1 + coin 6 1 ∧
    oddRow frame = coin 0 1 + coin 8 1 + coin 3 1 := by
  constructor
  · rw [evenRow,
      show frame.i*frame.a+frame.j*frame.b+frame.k*frame.c = 6 by decide,
      show frame.i*frame.b+frame.j*frame.c+frame.k*frame.a = 10 by decide,
      show frame.i*frame.c+frame.j*frame.a+frame.k*frame.b = 6 by decide]
  · rw [oddRow,
      show frame.i*frame.a+frame.j*frame.c+frame.k*frame.b = 0 by decide,
      show frame.i*frame.c+frame.j*frame.b+frame.k*frame.a = 8 by decide,
      show frame.i*frame.b+frame.j*frame.a+frame.k*frame.c = 3 by decide]

theorem last_nonzero (q : C22ProjectiveRoot) {k l : F} (hk : k ≠ 0) (hl : l ≠ 0) :
    coM q (k*l) frame ≠ 0 := by
  apply last_ne q (mul_ne_zero hk hl) frame 6
  rw [signed_offsets.1, signed_offsets.2]
  decide

/-- One signed dependence with the true row masks, including both distinct
rows over y. No target cardinality or nondeletion assertion is used. -/
theorem positive (q : C22ProjectiveRoot) (y k z l : F) (ε : Fin 2)
    (hk : k ≠ 0) (hl : l ≠ 0) :
    0 < loss q (sites (rows y k, cols z l ε)) := by
  apply actual_positive q on_rows on_short on_long y k z l hk (last_nonzero q hk hl)
    (rows y k) (cols z l ε)
  · exact join_even _ _
  · exact join_odd _ _
  · rw [cols]
    split
    · exact .inl ⟨join_even _ _, join_odd _ _⟩
    · exact .inr ⟨join_even _ _, join_odd _ _⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Balanced
end
