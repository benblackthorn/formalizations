module

public import ConductorDescent.Applications.OddRoster
import ConductorDescent.Applications.OddRelative
import Mathlib.Algebra.Field.ZMod

/-!
# Representatives for ordered masks

Start with a pair whose first mask is no later than its
second mask in the sorted list. The least relative multiplier
passes both filters, so the resulting triple occurs on the list.
-/

public section

namespace ConductorDescent.OddCatalog

/-- The two preimages use independent translations, a common dilation
and an optional reversal of the second row. -/
@[expose]
def Relates (S T X Y : Finset (ZMod 29)) : Prop :=
  ∃ a b c e, a ≠ 0 ∧ (c = a ∨ c = -a) ∧ S = pull a b X ∧ T = pull c e Y

variable {i j d : ℕ} {a b c e : ZMod 29} {S T X Y : Finset (ZMod 29)}

theorem Relates.lags (h : Relates S T X Y) (ho : Motion.OddPair S T) :
    ∀ t, 5 ∣ differenceCount X X t + differenceCount Y Y t := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨a, b, c, e, ha, hc, rfl, rfl⟩ := h
  intro t
  have hl := ho.lags (a⁻¹ * t)
  rw [pull_lag ha, mul_inv_cancel_left₀ ha] at hl
  rcases hc with rfl | rfl
  · rwa [pull_lag ha, mul_inv_cancel_left₀ ha] at hl
  · rwa [pull_lag (neg_ne_zero.mpr ha), neg_mul, mul_inv_cancel_left₀ ha,
      opposite_lag] at hl

private theorem least_bit (hj : j < width) (h : Represents T j a d)
    (hm : ∀ r < d, ¬Represents T j a r) : (earlier d).testBit j = false := by
  rw [earlier, Bool.eq_false_iff, ne_eq, Plane.anyBit_iff]
  rintro ⟨r, hr, he⟩
  have hd := h.2.1
  apply hm (r + 1) (by omega)
  apply h.change (by omega) (by omega)
  rw [Nat.testBit_or, Bool.or_eq_true] at he
  rcases he with he | he
  · exact Or.inl (same_mask hj hd (by omega) he)
  right
  have hx := same_mask hj hd (by omega) he
  rwa [show 28 - r = 29 - (r + 1) by omega, Nat.cast_sub (by omega),
    show (↑(29 : ℕ) : ZMod 29) = 0 by decide, zero_sub] at hx

theorem nonzero {r : ℕ} (hr : 0 < r) (hr' : r < 29) : (r : ZMod 29) ≠ 0 := by
  intro he
  exact hr'.not_ge (Nat.le_of_dvd hr ((ZMod.natCast_eq_zero_iff _ _).mp he))

theorem representative (ho : Motion.OddPair S T)
    (hi : i < width) (hj : j < width) (hij : i ≤ j)
    (ha : a ≠ 0) (hs : S = pull a b (sites i))
    (hc : c ≠ 0) (ht : T = pull c e (sites j)) :
    ∃ r ∈ roster, Relates S T (first r) (second r) := by
  obtain ⟨d, hr, hd, hm⟩ := least_representation (represents_exists ha hc ht)
  have hn := nonzero hr.1 hr.2.1
  have hb := least_bit hj hr hm
  obtain ⟨hp, _, c', e', hc', ht'⟩ := hr
  have h : Relates S T (sites i) (pull d 0 (sites j)) := ⟨a, b, c', e', ha, hc', hs, ht'⟩
  have hx : Aligned i j d := by
    intro t
    have hl := h.lags ho t
    rwa [pull_lag hn] at hl
  have hk := hx.close hn hi hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  refine ⟨⟨k, d - 1, i⟩, ?_, ?_⟩
  · simp only [roster, Finset.mem_sigma, Finset.mem_range, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, by omega, hi, ?_⟩
    rw [Nat.sub_add_cancel hp, selected, Nat.testBit_and, hx.possible_bit hn hj, flip_bit hi,
      Nat.testBit_shiftRight, Nat.add_comm k i, hb]
    rfl
  simp only [first, second, Nat.sub_add_cancel hp]
  exact h

end ConductorDescent.OddCatalog
