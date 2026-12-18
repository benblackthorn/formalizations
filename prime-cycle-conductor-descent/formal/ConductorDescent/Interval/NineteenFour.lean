module

public import ConductorDescent.Interval.NineteenPulse

/-!
# The support of a nonzero signed row

Opposite shifts have equal signs. Under the squared length bound,
each nonempty side contains exactly one pair of opposite shifts.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {Y : G → ℤ} {a b c s t : G}

/-- The two inverse pairs supporting the signs. -/
structure Four (Y : G → ℤ) (a b : G) : Prop where
  signed : Signed Y
  plus : heightSet Y 1 = {a,a⁻¹}
  minus : heightSet Y (-1) = {b,b⁻¹}

namespace Signed

variable (h : Signed Y)
include h

private theorem pair (bound : Bounded Y) {j : ℤ} (val : j = 1 ∨ j = -1)
    (pos : 0 < energy Y) : ∃ a, heightSet Y j = {a,a⁻¹} := by
  have := h.half val
  have := h.short bound
  have same (x : G) (hx : x ∈ heightSet Y j) : x⁻¹ ∈ heightSet Y j :=
    on_side.mpr ((h.symmetric x).trans (on_side.mp hx))
  have diff (x : G) (hx : x ∈ heightSet Y j) : x ≠ x⁻¹ := by
    apply h.distinct
    intro eq
    have := on_side.mp hx
    rw [eq,h.zero] at this
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (heightSet Y j).card by omega)
  have sub : ({a,a⁻¹} : Finset G) ⊆ heightSet Y j := by
    exact insert_subset ha (singleton_subset_iff.mpr (same a ha))
  refine ⟨a, Subset.antisymm ?_ sub⟩
  intro b hb
  by_contra miss
  have out : b⁻¹ ∉ ({a,a⁻¹} : Finset G) := by
    simp only [mem_insert,mem_singleton,inv_eq_iff_eq_inv,inv_inv] at miss ⊢
    exact fun e => miss e.symm
  have low := card_le_card (insert_subset hb (insert_subset (same _ hb) sub))
  have away : b ∉ insert b⁻¹ ({a,a⁻¹} : Finset G) :=
    fun hb' => miss ((mem_insert.mp hb').resolve_left (diff b hb))
  rw [card_insert_of_notMem away,card_insert_of_notMem out,
    card_pair (diff a ha)] at low
  omega

theorem four (bound : Bounded Y) (some : ∃ x, Y x ≠ 0) : ∃ a b, Four Y a b := by
  obtain ⟨x,nz⟩ := some
  have pos : 0 < energy Y :=
    lt_of_lt_of_le (sq_pos_of_ne_zero nz)
      (single_le_sum (f := fun t => Y t ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x))
  obtain ⟨a,plus⟩ := h.pair bound (.inl rfl) pos
  obtain ⟨b,minus⟩ := h.pair bound (.inr rfl) pos
  exact ⟨a,b,h,plus,minus⟩

end Signed

namespace Four

variable (P : Four Y a b)
include P

theorem pos : Y a = 1 := on_side.mp (by rw [P.plus]; simp)

theorem neg : Y b = -1 := on_side.mp (by rw [P.minus]; simp)

theorem left : a ≠ 1 := by
  intro eq
  have := P.pos
  rw [eq,P.signed.zero] at this
  omega

theorem right : b ≠ 1 := by
  intro eq
  have := P.neg
  rw [eq,P.signed.zero] at this
  omega

theorem mass : energy Y = 4 := by
  rw [← P.signed.half (.inl rfl),P.plus,card_pair (P.signed.distinct P.left)]
  rfl

end Four

end ConductorDescent.Interval.Nineteen
