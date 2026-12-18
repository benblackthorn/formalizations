module

public import ConductorDescent.Applications.OddColumns

/-!
# Counting corresponding bits modulo eight

Adding a selected site to a three-bit count toggles its first bit.
A carry reaches a later bit exactly when every earlier bit was set.
-/

public section

namespace ConductorDescent.Nineteen.Columns

open OddCatalog

/-- Three columns of a count, least significant first. -/
@[expose]
def count3 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, j =>
    let u := small (count3 f n)
    let a := f n
    let c := if j == 0 then a else if j == 1 then a &&& u 0 else a &&& u 0 &&& u 1
    u j ^^^ c

private theorem low_bit {j : ℕ} (hj : j < 3) (n : ℕ) :
    (n % 8).testBit j = n.testBit j := by
  rw [show (8 : ℕ) = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hj,
    Bool.true_and]

private theorem carry (x : ℕ) (a : Bool) {j : ℕ} (hj : j < 3) :
    (x.testBit j ^^ (if j == 0 then a else if j == 1 then a && x.testBit 0
      else a && x.testBit 0 && x.testBit 1)) = (x + if a then 1 else 0).testBit j := by
  have ht : ∀ y : Fin 8, ∀ b : Bool, ∀ k : Fin 3,
      (y.val.testBit k.val ^^ (if k.val == 0 then b else if k.val == 1 then
        b && y.val.testBit 0 else b && y.val.testBit 0 && y.val.testBit 1)) =
        (y.val + if b then 1 else 0).testBit k.val := by decide +kernel
  have he := ht ⟨x % 8, by omega⟩ a ⟨j, hj⟩
  dsimp only at he
  rw [low_bit hj, low_bit (by decide : 0 < 3), low_bit (by decide : 1 < 3),
    ← low_bit hj (x % 8 + _), Nat.mod_add_mod, low_bit hj] at he
  exact he

theorem counter_bit (f : ℕ → ℕ) (i n : ℕ) {j : ℕ} (hj : j < 3) :
    (count3 f n j).testBit i =
      (∑ k ∈ Finset.range n, if (f k).testBit i then 1 else 0 : ℕ).testBit j := by
  induction n generalizing j with
  | zero => simp [count3]
  | succ n ih =>
    simp only [count3, small_eq, Nat.testBit_xor, apply_ite (Nat.testBit · i),
      Nat.testBit_and, Finset.sum_range_succ, ih hj, ih (by decide : 0 < 3),
      ih (by decide : 1 < 3)]
    exact carry _ _ hj

end ConductorDescent.Nineteen.Columns
