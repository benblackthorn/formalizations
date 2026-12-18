module

public import ConductorDescent.NineMotion.Capacity.Rows

/-!
# Reading the support chains

Each step has one chosen lag. A jump may delete only this
lag. Its stride is one in an initial chain and 172 among
the four-lag tests and their descendants.
-/

public section

namespace ConductorDescent.NineMotion.Capacity

open Plane

variable {i j t u k : ℕ}

theorem interval_bit {a b : ℕ} (h : a ≤ b) :
    (2 ^ b - 2 ^ a).testBit i = true ↔ a ≤ i ∧ i < b := by
  have he : 2 ^ b - 2 ^ a = (2 ^ (b-a) - 1) <<< a := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel h]
  rw [he, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

theorem other_bit {x : ℕ} (hi : i < 28981) :
    (other x).testBit i = true ↔ ¬ x.testBit i = true := by
  rw [other, page, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  cases x.testBit i <;> decide

/-- The chosen lag at an address. -/
structure Pick (i t : ℕ) : Prop where
  lt : t < 29
  bit : (chosen t).testBit i = true

private theorem selection : anyBit chosen 29 = page ∧
    anyBit (fun x => chosen x &&& anyBit chosen x) 29 = 0 := by decide +kernel

theorem pick (hi : i < 28981) : ∃ t, Pick i t := by
  have he : (anyBit chosen 29).testBit i = true := by
    rw [selection.1, page, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  obtain ⟨t, ht, he⟩ := anyBit_iff.mp he
  exact ⟨t, ht, he⟩

private theorem Pick.le (ht : Pick i t) (hu : Pick i u) : t ≤ u := by
  by_contra! h
  have he : (anyBit (fun x => chosen x &&& anyBit chosen x) 29).testBit i = true := by
    apply anyBit_iff.mpr
    refine ⟨_, ht.lt, ?_⟩
    rw [Nat.testBit_and, ht.bit, Bool.true_and]
    exact anyBit_iff.mpr ⟨_, h, hu.bit⟩
  rw [selection.2, Nat.zero_testBit] at he
  exact Bool.false_ne_true he

theorem Pick.unique (ht : Pick i t) (hu : Pick i u) : t = u :=
  Nat.le_antisymm (ht.le hu) (hu.le ht)

theorem centered_bit (ht : Pick i t) (h : (support ((j+t) % 29)).testBit i = true) :
    (centered j).testBit i = true := by
  rw [centered, OddCatalog.small_eq, anyBit_iff]
  refine ⟨_, ht.lt, ?_⟩
  rw [Nat.testBit_and, ht.bit, h, Bool.true_and]

theorem keep_bit (hi : i < 28981) (ht : Pick i t) (hj : j < 29) (hn : j ≠ t)
    (hl : ¬ (lost k).testBit i = true) (hs : (support j).testBit i = true) :
    (support j).testBit (i+k) = true := by
  by_contra he
  apply hl
  refine anyBit_iff.mpr ⟨j, hj, ?_⟩
  rw [Nat.testBit_and, hs, Bool.true_and, other_bit hi, Nat.testBit_or,
    Bool.or_eq_true, Nat.testBit_shiftRight, Nat.add_comm k]
  exact not_or.mpr ⟨fun h => hn (Pick.unique ⟨hj, h⟩ ht), he⟩

theorem jump_bit (hi : i < 28981) (hj : jump.testBit i = true) :
    (i < 688 ∧ ¬ (lost 172).testBit i = true) ∨
      (860 ≤ i ∧ i < 28980) ∧ ¬ (lost 1).testBit i = true := by
  rw [jump, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
    Nat.testBit_and, Bool.and_eq_true, other_bit hi, other_bit hi, Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq, interval_bit (by decide)] at hj
  exact hj

theorem pass_bit (i : ℕ) (hp : pass.testBit i = true) :
    860 ≤ i ∧ ∃ e < 43, (within e).testBit i = true := by
  rw [pass, Nat.testBit_and, Bool.and_eq_true, interval_bit (by decide), anyBit_iff] at hp
  exact ⟨hp.1.1, hp.2⟩

theorem within_bit {e : ℕ} (hi : i < 28981) (hw : (within e).testBit i = true)
    (hj : j < 29) (h : (support j).testBit i = true) : (support j).testBit e = true := by
  rw [within, other_bit hi, anyBit_iff] at hw
  by_contra he
  exact hw ⟨j, hj, by rwa [ite_eq_right he]⟩

private theorem branches : anyBit (fun j => support j ^^^ (support j >>> 43)) 29 &&&
    (2 ^ 129 - 1) = 0 ∧ (2 ^ 172 - 1) &&& jump = 2 ^ 172 - 1 := by decide +kernel

theorem support_copy (hi : i < 129) (hj : j < 29) (hs : (support j).testBit i = true) :
    (support j).testBit (i+43) = true := by
  have he : ¬ (support j ^^^ (support j >>> 43)).testBit i = true := by
    intro hx
    have hm : (anyBit (fun j => support j ^^^ (support j >>> 43)) 29 &&&
        (2 ^ 129 - 1)).testBit i = true := by
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
      exact anyBit_iff.mpr ⟨_, hj, hx⟩
    rw [branches.1, Nat.zero_testBit] at hm
    exact Bool.false_ne_true hm
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm 43, hs, Bool.true_xor,
    Bool.not_eq_true'] at he
  exact Bool.eq_true_of_not_eq_false he

theorem branch_jump (hi : i < 172) : ¬ (lost 172).testBit i = true := by
  have he : (2 ^ 172 - 1).testBit i = true := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  rw [← branches.2, Nat.testBit_and, Bool.and_eq_true] at he
  rcases jump_bit (by omega) he.2 with h | h
  · exact h.2
  omega

end ConductorDescent.NineMotion.Capacity
