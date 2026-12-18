module

public import ConductorDescent.Applications.OddRepresentative

/-!
# Every retained triple gives opposite masks

Read the four threshold bits of each lag in the lower half.
Their agreement gives the required congruence, and reflection
takes care of all other nonzero lags.
-/

public section

namespace ConductorDescent.OddCatalog

variable {S T : Finset (ZMod 29)}

private theorem lower_lag (h : ∀ n < 56, keyBit S false n = keyBit T true n)
    {t : ℕ} (ht : 0 < t) (ht' : t ≤ 14) :
    5 ∣ differenceCount S S t + differenceCount T T t := by
  have hh (a : ℕ) (ha : a < 4) :
      a < residue S false t ↔ a < residue T true t := by
    have hx := h (4 * (14 - t) + a) (by omega)
    rwa [keyBit, keyBit, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
      show (4 * (14 - t) + a) % 4 = a by omega,
      show 14 - (4 * (14 - t) + a) / 4 = t by omega] at hx
  have he : residue S false t = residue T true t := by
    have hs : residue S false t < 5 := by simp only [residue, Bool.false_eq_true, ite_false]; omega
    have hu : residue T true t < 5 := by simp only [residue, ite_true]; omega
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact (lt_irrefl _) ((hh _ (by omega)).mpr hl)
    · exact (lt_irrefl _) ((hh _ (by omega)).mp hl)
  simp only [residue, Bool.false_eq_true, ite_false, ite_true] at he
  omega

private theorem all_lags (hs : Allowed S) (ht : Allowed T)
    (h : ∀ n < 56, keyBit S false n = keyBit T true n) : Motion.OddPair S T := by
  refine ⟨hs, ht, fun t => ?_⟩
  by_cases hz : t = 0
  · have he (X : Finset (ZMod 29)) : differenceCount X X 0 = X.card := by
      rw [Motion.overlap, ← Finset.card_filter]
      simp
    rw [hz, he, he]
    exact dvd_add hs.2.2 ht.2.2
  by_cases hl : t.val ≤ 14
  · simpa only [ZMod.natCast_zmod_val] using lower_lag h (ZMod.val_pos.mpr hz) hl
  have hx := t.val_lt
  have he := lower_lag h (t := 29 - t.val) (by omega) (by omega)
  rwa [Nat.cast_sub hx.le, show (↑(29 : ℕ) : ZMod 29) = 0 by decide,
    ZMod.natCast_zmod_val, zero_sub, opposite_lag, opposite_lag] at he

private theorem matched {d k i : ℕ} (hi : i < width) (hd : (d : ZMod 29) ≠ 0)
    (he : (possible d k).testBit i = true) :
    Motion.OddPair (sites i) (pull d 0 (sites (i + k))) := by
  rw [possible, Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm k i, Bool.and_eq_true,
    flip_bit hi, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Plane.anyBit_iff] at he
  have hj : i + k < width := by
    have h := he.1
    rw [space, Nat.testBit_two_pow_sub_one, decide_eq_true_iff] at h
    exact h
  apply all_lags (permitted hi)
  · unfold Allowed
    rw [pull_card hd]
    exact permitted hj
  intro n hn
  have hx : (key 1 0 n ^^^ (key d space n >>> k)).testBit i ≠ true :=
    fun he' => he.2 ⟨n, hn, he'⟩
  rwa [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm k i, key_bit hj hd,
    key_bit (d := 1) hi (by decide), space_bit hj, Nat.zero_testBit, Nat.cast_one, pull_id,
    Bool.eq_false_iff.symm, show ∀ b c : Bool, (b ^^ c) = false ↔ b = c from by decide] at hx

theorem genuine {r : (_ : ℕ) × (_ : ℕ) × ℕ} (hr : r ∈ roster) :
    Motion.OddPair (first r) (second r) := by
  rw [roster, Finset.mem_sigma, Finset.mem_range, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_filter, Finset.mem_range, selected, Nat.testBit_and, Bool.and_eq_true] at hr
  exact matched hr.2.2.1 (nonzero (by omega) (by omega)) hr.2.2.2.1

end ConductorDescent.OddCatalog
