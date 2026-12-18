module

public import ConductorDescent.Applications.OddSorted
import ConductorDescent.Applications.OddPop
public import Mathlib.Data.Finset.Sigma

/-!
# Counting candidate dilates without repetitions

Keep powers of two only until the first return of the mask.
The number of retained slots can be counted directly, including
all masks with short orbits.
-/

public section

namespace ConductorDescent.OddCatalog

/-- Column of masks unchanged on replacing j by d times j. -/
@[expose]
def unchanged (d : ℕ) : ℕ :=
  flip (Plane.anyBit (fun j => entry j ^^^ entry ((d * j) % 29)) 29)

/-- Columns that have already returned by the k-th step. -/
@[expose]
def returned (k : ℕ) : ℕ := Plane.anyBit (fun a => unchanged (2 ^ (a + 1) % 29)) k

/-- Pairs of a retained dilation exponent and a proposed mask index. -/
@[expose]
def slots : Finset ((_ : ℕ) × ℕ) :=
  (Finset.range 28).sigma fun k =>
    (Finset.range width).filter fun i => (flip (returned k)).testBit i

/-- The mask at the indicated time dilation. -/
@[expose]
def base (r : (_ : ℕ) × ℕ) := pull (2 ^ r.1) 0 (sites r.2)

theorem slot_count : slots.card = 3715389 := by
  have he : total (fun k => pop (flip (returned k))) 28 = 3715389 := by decide +kernel
  rw [slots, Finset.card_sigma]
  simpa only [total_sum, pop_count] using he

theorem slot_bounds {r : (_ : ℕ) × ℕ} (h : r ∈ slots) : r.1 < 28 ∧ r.2 < width := by
  rw [slots, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at h
  exact ⟨h.1, h.2.1⟩

private theorem unchanged_bit {d i : ℕ} (hi : i < width) (hd : d < 29)
    (he : pull d 0 (sites i) = sites i) : (unchanged d).testBit i = true := by
  rw [unchanged, flip_bit hi, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Plane.anyBit_iff]
  rintro ⟨j, hj, hx⟩
  have hh := Finset.ext_iff.mp he (j : ZMod 29)
  rw [pull_mem, add_zero, at_site, at_site, ZMod.val_mul, ZMod.val_natCast_of_lt hj,
    ZMod.val_natCast_of_lt hd] at hh
  rw [Nat.testBit_xor, Bool.eq_iff_iff.mpr hh] at hx
  simp at hx

theorem no_return {r : (_ : ℕ) × ℕ} (h : r ∈ slots) {k : ℕ} (hk : 0 < k) (hl : k ≤ r.1) :
    pull (2 ^ k) 0 (sites r.2) ≠ sites r.2 := by
  have hi := (slot_bounds h).2
  have hb := (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2
  rw [flip_bit hi, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, returned, Plane.anyBit_iff] at hb
  intro he
  apply hb
  refine ⟨k - 1, by omega, ?_⟩
  rw [Nat.sub_add_cancel hk]
  apply unchanged_bit hi (Nat.mod_lt _ (by decide))
  rw [← ZMod.val_natCast, ZMod.natCast_zmod_val, Nat.cast_pow, Nat.cast_ofNat]
  exact he

end ConductorDescent.OddCatalog
