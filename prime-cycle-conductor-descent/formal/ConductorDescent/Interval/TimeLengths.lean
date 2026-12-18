module

public import ConductorDescent.Interval.PackSize

/-!
# Counting cycles from the lengths in a packing
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

variable {k q : ℕ} {X : Multiset ℂ} {L : List ℕ}

theorem Packing.eight (h : Packing k X L) (ko : Odd k) (least : 7 = k.minFac)
    (size : L.sum = 56) : L.length ≤ 8 := by
  have := (h.reserve ko least).1
  omega

theorem Packing.six (h : Packing k X L) (ko : Odd k) (least : 7 = k.minFac)
    (size : L.sum = 56) (mem : q ∈ L) (ne : q ≠ 7) : L.length ≤ 6 := by
  obtain ⟨_, ⟨_, odd⟩, bound⟩ := h.reserve ko least
  obtain ⟨qp, dv, _⟩ := h.part mem
  have low := Nat.minFac_le_of_dvd qp.two_le dv
  have := bound q mem
  omega

private theorem Packing.gap (h : Packing k X L) (ko : Odd k) (least : 7 = k.minFac) :
    (L.sum = 7 * L.length ∨ 7 * L.length + 4 ≤ L.sum) ∧
    (19 ∈ L → L.sum = 7 * L.length + 12 ∨ 7 * L.length + 16 ≤ L.sum) := by
  induction h with
  | nil => simp
  | @cons r _ _ _ rp dv _ _ ih =>
    obtain ⟨j, odd⟩ := ko.of_dvd_nat dv
    have lo := Nat.minFac_le_of_dvd rp.two_le dv
    have ne : r ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) rp
    rw [List.sum_cons, List.length_cons, List.mem_cons]
    refine ⟨by omega, ?_⟩
    rintro (same | mem)
    · omega
    · have := ih.2 mem
      omega

theorem Packing.four (h : Packing k X L) (ko : Odd k) (least : 7 = k.minFac)
    (size : L.sum = 56) (mem : 19 ∈ L) : L.length ≤ 4 := by
  obtain ⟨_, ⟨_, odd⟩, _⟩ := h.reserve ko least
  have := (h.gap ko least).2 mem
  omega

end ConductorDescent.Interval.Time
