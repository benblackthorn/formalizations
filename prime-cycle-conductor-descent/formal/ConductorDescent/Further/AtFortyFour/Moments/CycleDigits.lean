module

public import ConductorDescent.Further.AtFortyFour.Moments.SignedSlice
import ConductorDescent.Applications.CycleIndexing

/-!
# The first two moments on one packet

A full cycle of three contributes each possible digit once at
conductor nine and three identical digits at every larger conductor.
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift

open Finset

/-- Select the first or second moment of the next digit. -/
abbrev Power (d : ℕ) := d = 1 ∨ d = 2

/-- Target packet moment modulo three. Only terminal squares contribute two per triple. -/
@[expose]
def goal (last : Bool) (d size : ℕ) : ZMod 3 :=
  if last ∧ d = 2 then 2 * (↑(size/3 : ℕ) : ZMod 3) else 0

/-- The next ternary digit is the last one exactly when the larger conductor is nine. -/
@[expose]
def terminal (n : ℕ) : Bool := decide (n = 0)

theorem next_periodic (x n : ℕ) : nextDigit (x % 3^(n+2)) = nextDigit x := by
  have h : 9 ∣ 3^(n+2) := pow_dvd_pow 3 (by omega : 2 ≤ n+2)
  rw [← next_mod (x % _), Nat.mod_mod_of_dvd _ h, next_mod]

variable {n d : ℕ}

private theorem one_cycle (hd : Power d) (r : ℕ) (hr : r < 3^(n+1)) :
    ∑ t : Fin 3, nextDigit (r + 3^(n+1)*t.val) ^ d =
      if n = 0 ∧ d = 2 then 2 else 0 := by
  cases n with
  | zero =>
    have h : ∀ (a : Fin 3) (k : Fin 3), Power k.val →
        ∑ t : Fin 3, nextDigit (a.val + 3*t.val) ^ k.val =
          if 0 = (0 : ℕ) ∧ k.val = 2 then 2 else 0 := by decide +kernel
    exact h ⟨r,hr⟩ ⟨d,by unfold Power at hd; omega⟩ hd
  | succ n =>
    have dv : 9 ∣ 3^(n+2) := pow_dvd_pow 3 (by omega : 2 ≤ n+2)
    have e (t : Fin 3) : nextDigit (r + 3^(n+2)*t.val) = nextDigit r := by
      rw [← next_mod (r + _), Nat.add_mod, Nat.mod_eq_zero_of_dvd (dv.mul_right _),
        add_zero, Nat.mod_mod, next_mod]
    simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp [show (3 : ZMod 3) = 0 by decide]

theorem packet_goal {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (3^(n+2))) (hd : Power d)
    {ι : Type*} [Fintype ι] (e : ι → ℕ) (hz : ∑ x, ζ ^ e x = 0) :
    ∑ x, nextDigit (e x) ^ d = goal (terminal n) d (Fintype.card ι) := by
  let A (x : ι) := e x % 3^(n+2)
  have zero : ∑ x, ζ ^ A x = 0 := by simpa only [A, ← pow_eq_pow_mod _ hζ.pow_eq_one] using hz
  obtain ⟨k,c,f,hc,hf⟩ := prime_power_indexing Nat.prime_three hζ A
    (fun x => Nat.mod_lt _ (by positivity)) zero
  have eq (x) : nextDigit (e x) = nextDigit (A x) := (next_periodic _ _).symm
  rw [← Fintype.card_congr f, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    ← f.sum_comp, Fintype.sum_prod_type]
  simp only [eq, hf, one_cycle hd _ (hc _), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, goal, terminal, decide_eq_true_eq, Nat.mul_div_cancel _ (by decide : 0 < 3)]
  split <;> ring

theorem selected_goal {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (3^(n+2))) (hd : Power d)
    {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] (e : ι → ℕ)
    (hz : ∑ x, (if P x then ζ ^ e x else 0) = 0) :
    ∑ x, (if P x then nextDigit (e x) ^ d else 0) =
      goal (terminal n) d (∑ x, if P x then 1 else 0) := by
  let z := univ.filter P
  have zero : ∑ x : z, ζ ^ e x = 0 := by
    rw [sum_coe_sort z (fun x => ζ ^ e x), sum_filter]
    exact hz
  have h := packet_goal hζ hd (fun x : z => e x) zero
  rw [sum_coe_sort z (fun x => nextDigit (e x) ^ d), sum_filter, Fintype.card_coe] at h
  simpa only [sum_boole, Nat.cast_id] using h

end Lift

end ConductorDescent.FortyFour
