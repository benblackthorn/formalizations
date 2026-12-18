module

public import ConductorDescent.Applications.OddKey

/-!
# Certified key order

Every row has minimum score under the unit and sign choices.
Successive scores strictly increase, and the primary keys
strictly increase across any four steps.
-/

public section

namespace ConductorDescent.OddCatalog

private theorem minima : Plane.anyBit (fun d =>
    gt (word 1 (entry 29)) (word (d + 1) space) 86 |||
    gt (word 1 (entry 29)) (word (d + 1) 0) 86) 28 = 0 := by decide +kernel

private theorem increasing :
    gt (fun i => word 1 (entry 29) i >>> 1) (word 1 (entry 29)) 86 = 2 ^ (width - 1) - 1 :=
  by decide +kernel

private theorem step_four :
    gt (fun i => key 1 (entry 29) i >>> 4) (key 1 (entry 29)) 56 = 2 ^ (width - 4) - 1 :=
  by decide +kernel

variable {i j : ℕ}

private theorem minimum_at (hi : i < width) (d : ℕ) (hd : d < 28) (s : ℕ)
    (hs : s = space ∨ s = 0) :
    score (sites i) (sign i) ≤ score (pull (d + 1 : ℕ) 0 (sites i)) (s.testBit i) := by
  have hn : (↑(d + 1 : ℕ) : ZMod 29) ≠ 0 := by
    rw [ne_eq, ← ZMod.val_eq_zero, ZMod.val_natCast_of_lt (by omega)]
    omega
  by_contra! he
  have hbit : (gt (word 1 (entry 29)) (word (d + 1) s) 86).testBit i = true := by
    rw [gt_bit hi]
    simp_rw [word_bit hi hn, word_actual hi]
    exact he
  have hzero := congrArg (fun x : ℕ => x.testBit i) minima
  change (Plane.anyBit _ _).testBit i = Nat.testBit 0 i at hzero
  rw [Nat.zero_testBit] at hzero
  have ho := mt Plane.anyBit_iff.mpr (Bool.eq_false_iff.mp hzero)
  apply ho
  refine ⟨d, hd, ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true]
  rcases hs with hs | hs <;> rw [hs] at hbit
  · exact Or.inl hbit
  exact Or.inr hbit

theorem minimum_score (hi : i < width) {a : ZMod 29} (ha : a ≠ 0) (e : Bool) :
    score (sites i) (sign i) ≤ score (pull a 0 (sites i)) e := by
  have hh := a.val_lt
  have hn : a.val ≠ 0 := mt (ZMod.val_eq_zero _).mp ha
  have he : (↑(a.val - 1 + 1 : ℕ) : ZMod 29) = a := by
    rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
  cases e
  · have h := minimum_at hi (a.val - 1) (by omega) 0 (Or.inr rfl)
    rwa [he, Nat.zero_testBit] at h
  have h := minimum_at hi (a.val - 1) (by omega) space (Or.inl rfl)
  rwa [he, space_bit hi] at h

private theorem step_one (hi : i + 1 < width) :
    score (sites i) (sign i) < score (sites (i + 1)) (sign (i + 1)) := by
  have he := congrArg (fun m : ℕ => m.testBit i) increasing
  change (gt _ _ _).testBit i = Nat.testBit (2 ^ (width - 1) - 1) i at he
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)] at he
  rw [gt_bit (by omega)] at he
  simp only [Nat.testBit_shiftRight, Nat.add_comm 1 i, word_actual hi,
    word_actual (i := i) (by omega)] at he
  exact he

theorem sorted (hij : i < j) (hj : j < width) :
    score (sites i) (sign i) < score (sites j) (sign j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with h | rfl
    · exact (ih h (by omega)).trans (step_one hj)
    exact step_one hj

theorem close (h : stamp (sites i) (sign i) = stamp (sites j) (sign j)) (hj : j < width) :
    j < i + 4 := by
  by_contra! hn
  have hi : i + 4 < width := by omega
  have he := congrArg (fun m : ℕ => m.testBit i) step_four
  change (gt _ _ _).testBit i = Nat.testBit (2 ^ (width - 4) - 1) i at he
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true (by omega), gt_bit (by omega)] at he
  simp only [Nat.testBit_shiftRight, Nat.add_comm 4 i, key_actual hi,
    key_actual (i := i) (by omega)] at he
  have ht : stamp (sites i) (sign i) < stamp (sites (i + 4)) (sign (i + 4)) := he
  rw [h] at ht
  rcases Nat.lt_or_eq_of_le hn with h₁ | h₁
  · exact ht.not_ge (stamp_mono (sorted h₁ hj).le)
  exact ht.ne (by rw [h₁])

end ConductorDescent.OddCatalog
