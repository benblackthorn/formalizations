module

public import ConductorDescent.Applications.PentagonPile

/-!
# A lower bound on column populations

Each column is a set of row addresses. Counting occurrences at
each address simultaneously suffices for both the number of
available positions and the total incidence at four lags.
-/

public section

namespace ConductorDescent.NineMotion.Capacity

open Pentagon.Binary

/-- The lower threshold is nine, or ten when required. -/
@[expose]
def enough (xs : List ℕ) (ten : Bool) : ℕ :=
  let a := compress xs
  let b := compress a.2
  let c := compress b.2
  let d := compress c.2
  let e := compress d.2
  e.1 ||| (d.1 &&& (c.1 ||| b.1 ||| if ten then 0 else a.1))

private theorem five_digits (a b c d e ten : Bool) :
    (if ten then 10 else 9) ≤ digit a + 2 * digit b + 4 * digit c +
      8 * digit d + 16 * digit e →
    (e || (d && (c || b || if ten then false else a))) = true := by
  decide +revert

theorem enough_bit {xs : List ℕ} {ten : Bool} {i : ℕ}
    (hi : (if ten then 10 else 9) ≤ tally i xs) (hh : tally i xs < 32) :
    (enough xs ten).testBit i = true := by
  let a := compress xs
  let b := compress a.2
  let c := compress b.2
  let d := compress c.2
  let e := compress d.2
  have ha : digit (a.1.testBit i) + 2 * tally i a.2 = tally i xs :=
    tally_compress i xs
  have hb : digit (b.1.testBit i) + 2 * tally i b.2 = tally i a.2 :=
    tally_compress i a.2
  have hc : digit (c.1.testBit i) + 2 * tally i c.2 = tally i b.2 :=
    tally_compress i b.2
  have hd : digit (d.1.testBit i) + 2 * tally i d.2 = tally i c.2 :=
    tally_compress i c.2
  have he : digit (e.1.testBit i) + 2 * tally i e.2 = tally i d.2 :=
    tally_compress i d.2
  change (e.1 ||| (d.1 &&& (c.1 ||| b.1 ||| if ten then 0 else a.1))).testBit i = true
  simp only [Nat.testBit_or, Nat.testBit_and, apply_ite (fun x : ℕ => x.testBit i),
    Nat.zero_testBit]
  apply five_digits
  omega

theorem tally_bound (i : ℕ) (xs : List ℕ) : tally i xs ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [tally, List.length_cons, digit]
    split <;> omega

end ConductorDescent.NineMotion.Capacity
