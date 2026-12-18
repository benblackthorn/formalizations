module

public import ConductorDescent.Applications.TwinDiagonal
public import ConductorDescent.Applications.TwinAccounting

/-!
# A group index is intrinsic to the ten-set

The certified free count forces the group number in all
windows. Two occurrences of one set would have equal
membership and group bits, contrary to the strict order.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

open Triples

variable {a b w n i j d : ℕ}

theorem verified (hc : ceiling a w d = n) (hn : n ≤ 59803) :
    valid a w d = true ∧ OddCatalog.pop (eligible a w d) = n := by
  rw [ceiling] at hc
  split at hc
  · exact ⟨‹_›, hc⟩
  omega

theorem Budget.free_group (h : Budget a w n) (hi : a ≤ i) (hi' : i < a + w) :
    rankDefect i = group i := by
  induction h with
  | @piece a w d n hc hg =>
    obtain ⟨ha, hb, hn⟩ := hg
    have hv := (verified hc hn).1
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at hv
    have hi₀ : i - a < w := by omega
    have he : seed (i + 0) = seed (a + (i - a)) := by rw [Nat.add_zero, Nat.add_sub_cancel' hi]
    have h₁ := same_rank (by decide : 0 < 1) hi₀ he
    have h₂ := mask_bit hi₀
    rw [← hv.2] at h₂
    rw [rankDefect, h₁, (tally_bit hi₀).mp h₂]
    unfold group at *
    split_ifs at * <;> omega
  | @append a w n r m h g ih ig =>
    rcases lt_or_ge i (a + w) with hh | hh
    · exact ih hi hh
    exact ig hh (by omega)

private theorem label_eq (hi : i < 24739) (hj : j < 24739)
    (hs : seed i = seed j) (hg : group i = group j) (k : ℕ) :
    (label k).testBit i = (label k).testBit j := by
  rw [label]
  split
  · rename_i hl
    have he := Finset.ext_iff.mp hs (k : ZMod 29)
    rw [seed, seed, mem_read, mem_read, ZMod.val_natCast_of_lt hl] at he
    exact Bool.eq_iff_iff.mpr he
  rw [Nat.testBit_xor, Nat.testBit_xor, mask_bit hi, mask_bit hj, DigitCheck.mask,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  have he : i < endIndex (k - 29) ↔ j < endIndex (k - 29) := by
    unfold group at hg
    unfold endIndex
    split <;> split_ifs at hg <;> omega
  simp only [he]

theorem ordered {label : ℕ → ℕ} (hn : n ≤ OddCatalog.width)
    (increasing : OddCatalog.gt (fun j => label j >>> 1) label d = DigitCheck.mask (n - 1))
    (hi : i < n) (hj : j < n)
    (hs : ∀ k < d, (label k).testBit i = (label k).testBit j) : i = j := by
  have same := rank_congr hs
  let f (i : ℕ) := OddCatalog.rank (fun k => (label k).testBit i) d
  have step (k : ℕ) (hk : k < n - 1) : f k < f (k + 1) := by
    have hm := mask_bit hk
    rw [← increasing, OddCatalog.gt_bit (show k < OddCatalog.width by omega)]
      at hm
    simpa only [f, Nat.testBit_shiftRight, Nat.add_comm 1] using hm
  have lt (u v : ℕ) (hu : u < v) (hv : v < n) : f u < f v := by
    induction v with
    | zero => omega
    | succ v ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with he | rfl
      · exact (ih he (by omega)).trans (step v (by omega))
      exact step _ (by omega)
  rcases lt_trichotomy i j with he | he | he
  · exact False.elim ((lt i j he hj).ne same)
  · exact he
  exact False.elim ((lt j i he hi).ne same.symm)

theorem distinct (h : Budget 0 24739 59803) (hi : i < 24739) (hj : j < 24739)
    (hs : seed i = seed j) : i = j := by
  have hg : group i = group j := by
    rw [← h.free_group (Nat.zero_le _) hi, ← h.free_group (Nat.zero_le _) hj]
    exact same_rank (a := i) (b := j) (by decide : 0 < 1) (by decide : 0 < 1) hs
  exact ordered (n := 24739) (d := 33) (label := label) (by decide)
    increasing hi hj (fun k _ => label_eq hi hj hs hg k)

end ConductorDescent.Twin
