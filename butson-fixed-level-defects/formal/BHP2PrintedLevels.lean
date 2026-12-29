module

public import BHP2FiniteTowers
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
import BHMainExceptionalUnits
import Mathlib.RingTheory.RootsOfUnity.Complex

public section

noncomputable section
namespace BHP2Finite.Series
open BHT11Levels (exceptional)

/-- Positive levels only. The quantifier includes k=m via dvd_refl. -/
@[expose] def multiples (m : ℕ) : Prop :=
  ∀ (k : ℕ) [NeZero k], m ∣ k →
    ∃ (ζ : ℂ) (hz : IsPrimitiveRoot ζ k), outcome hz

variable {m : ℕ} [NeZero m]

theorem excludes_signs (u : (ZMod m)ˣ)
    (strict : Nat.gcd ((u : ZMod m).val ^ 2 - 1) m < m) :
    u ≠ 1 ∧ u ≠ -1 := by
  have impossible (e : (u : ZMod m)^2 = 1) : False := by
    have div : m ∣ ((u : ZMod m).val ^ 2 - 1) := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      by_cases h : 1 ≤ (u : ZMod m).val ^ 2
      · have a := congrArg (fun t : ℕ => (t : ZMod m)) (Nat.sub_add_cancel h)
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, ZMod.natCast_zmod_val, e] at a
        exact add_right_cancel (a.trans (zero_add (1 : ZMod m)).symm)
      · rw [Nat.sub_eq_zero_of_le (le_of_lt (lt_of_not_ge h)), Nat.cast_zero]
    rw [Nat.gcd_eq_right div] at strict
    exact (lt_irrefl m) strict
  constructor
  · intro h
    apply impossible
    rw [h]
    exact one_pow 2
  · intro h
    apply impossible
    rw [h]
    change (-1 : ZMod m)^2 = 1
    rw [pow_two, neg_mul_neg, one_mul]

theorem inherited {k : ℕ} [NeZero k] (base : ¬ exceptional m) (d : m ∣ k) :
    ¬ exceptional k := by
  intro bad
  have pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have le : m ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne k)) d
  unfold exceptional at base bad
  have it : m = 5 ∧ k = 6 := by
    have h2 : 2 ≤ m := lt_of_le_of_ne pos (fun h => base (.inl h.symm))
    have h3 : 3 ≤ m := lt_of_le_of_ne h2 (fun h => base (.inr (.inl h.symm)))
    have h4 : 4 ≤ m := lt_of_le_of_ne h3 (fun h => base (.inr (.inr (.inl h.symm))))
    have h5 : 5 ≤ m := lt_of_le_of_ne h4 (fun h => base (.inr (.inr (.inr (.inl h.symm)))))
    have upper : 5 ≤ k := le_trans h5 le
    have six : k = 6 := by
      rcases bad with rfl | rfl | rfl | rfl | rfl <;> revert upper <;> decide
    have capped : m ≤ 6 := six ▸ le
    have strict : m < 6 :=
      lt_of_le_of_ne capped (fun h => base (.inr (.inr (.inr (.inr h)))))
    exact ⟨le_antisymm (Nat.le_of_lt_succ strict) h5, six⟩
  rw [it.1, it.2] at d
  exact (by decide : ¬ (5 ∣ 6)) d

/-- The reciprocal unit is selected at the actual level k, not copied from m. -/
theorem all_levels (base : ¬ exceptional m) : multiples m := by
  intro k inst d
  have hk : 0 < k := Nat.pos_of_ne_zero inst.1
  obtain ⟨w, a, b⟩ := BHMain.Exceptional.outside hk (inherited base d)
  have hz := Complex.isPrimitiveRoot_exp k inst.1
  exact ⟨_, hz, physical hz w.val_inv (fun e => a (Units.ext e)) (fun e => b (Units.ext e))⟩

/-- The second printed inequality suffices for the assertion on all multiples. -/
theorem printed (u : (ZMod m)ˣ)
    (second : Nat.gcd ((u : ZMod m).val ^ 2 - 1) m < m) : multiples m := by
  obtain ⟨pos, neg⟩ := excludes_signs u second
  exact all_levels (fun small => (BHMain.Exceptional.units small u).elim pos neg)

theorem prime_levels {p : ℕ} (hp : p.Prime) (lower : 5 ≤ p) : multiples p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  apply all_levels
  intro bad
  unfold exceptional at bad
  have e : p = 6 := by
    rcases bad with rfl | rfl | rfl | rfl | rfl <;> revert lower <;> decide
  rw [e] at hp
  exact (by decide : ¬ Nat.Prime 6) hp

theorem nine : multiples 9 := by
  apply all_levels
  unfold exceptional
  decide

end BHP2Finite.Series
