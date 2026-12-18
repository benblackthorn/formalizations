module

public import ConductorDescent.Applications.TwinTrace
public import ConductorDescent.Applications.TwinRecords
import ConductorDescent.Applications.TwinWindows
import ConductorDescent.Applications.TwinReject

/-!
# Exclusion at the canonical ten-sets

Choose the correct window by its triple of physical masks.
The test at the selected assignment rules out the
corresponding system of trace equations.
-/

public section

namespace ConductorDescent.Twin

open Progression (Coeffs)

open Motion DigitCheck

open Triples

variable {p w a k : ℕ} {L S D : Part} {u v : Coeffs}

private theorem cutting (hp : p < w) (a c : ℕ) :
    read (cut a w c) p = read (fun i => field (29 * c + i)) (a + p) := by
  ext x
  rw [mem_read, mem_read, cut, OddCatalog.small_eq, Nat.testBit_and, Nat.testBit_shiftRight,
    mask_bit hp, Bool.and_true]

private theorem at_window (hh : passes a w k = true) (hp : p < w) (hw : w ≤ OddCatalog.width)
    (hL : L.card = 10) (hr : Placed L S D)
    (hu : Signs L u) (hv : Signs S v) (hc : (positive v).card = S.card / 2)
    (hl : Law L S D u v) (he : item (a + p) = (L, S, D)) : False := by
  have ht : (read (cut a w 0) p, read (cut a w 1) p, read (cut a w 2) p) = (L, S, D) := by
    rw [cutting hp, cutting hp, cutting hp]
    simp only [Nat.zero_add, Nat.mul_zero, Nat.mul_one,
      show 29 * 2 = 58 from rfl]
    exact he
  rw [Prod.mk.injEq, Prod.mk.injEq] at ht
  obtain ⟨rfl, rfl, rfl⟩ := ht
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
  have hk := mask_bit hp
  rw [← hh.1.2, Nat.testBit_and, mask_bit hp, Bool.and_true,
    bit_size (hp.trans_le hw) hh.1.1] at hk
  rw [hk] at hc
  obtain ⟨o, ho, hx⟩ := hv.choose hp hw hh.1.1 hk hc
  exact reject (hl.solve hr hL hu hp ho hx) (field_bound hp ho) (ite_eq_left rfl)
    (fun _ hi => vector_sign hu hL hi) hh.2

theorem canonical (hn : Normal L) (hr : Placed L S D)
    (hu : Signs L u) (hv : Signs S v) (hc : (positive v).card = S.card / 2)
    (hl : Law L S D u v) : False := by
  obtain ⟨i, hi, he⟩ := lookup (x := (L, S, D)) (mem_placements.mpr ⟨hn, hr⟩)
  obtain ⟨a, w, k, ha, hi', hw, hh⟩ := checked i (by omega) (by omega)
  exact at_window hh (show i - a < w by omega) hw hn.card hr hu hv hc hl
    (by rwa [Nat.add_sub_cancel' ha])

end ConductorDescent.Twin
