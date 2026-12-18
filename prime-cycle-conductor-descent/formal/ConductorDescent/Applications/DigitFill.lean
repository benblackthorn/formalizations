module

public import ConductorDescent.Applications.DigitRestriction

/-!
# Solving for the initial coordinates

The last coordinate is one. Read the rows in descending
pivot order, prescribing values for any free coordinates.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Recover the last t unknowns, using U for the free coordinates. -/
@[expose]
def fill (w k : ℕ) (P U : ℕ → Lanes) : ℕ → ℕ → Lanes
  | 0, i => if i = k then mark (mask w) else blank
  | t + 1, i =>
    let j := k - 1 - t
    let f := fill w k P U t
    if i = j then
      select (hit w P j)
        (minus (total (fun a => times (get w (j + 1 + a) (P j)) (f (j + 1 + a))) (k - j)))
        (U j)
    else f i

/-- The proposals agree with the chosen free coordinates. -/
@[expose]
def Agrees (w p k : ℕ) (P U : ℕ → Lanes) (y : Word) : Prop :=
  ∀ j < k, coeff w p j (P j) = 0 → (U j).atBit p = y j

variable {w p k m j t : ℕ} {M U : ℕ → Lanes} {x : Word}

private theorem unknown (h : Satisfies w p (k + 1) m M x) (hp : p < w) (hj : j < k)
    (hn : coeff w p j (pivot w (k + 1) m M j) ≠ 0) :
    -(∑ a ∈ Finset.range (k - j),
      coeff w p (j + 1 + a) (pivot w (k + 1) m M j) * x (j + 1 + a)) = x j := by
  have he : score w p (k + 1) (pivot w (k + 1) m M j) x = 0 :=
    (h.clear hp j).normal hp j
  have hl := Nat.lt_succ_of_lt hj
  have aux (f : ℕ → ZMod 5) :
      ∑ i ∈ Finset.range (k + 1), f i =
      ∑ i ∈ Finset.range (j + 1), f i + ∑ a ∈ Finset.range (k - j), f (j + 1 + a) := by
    rw [← Finset.sum_range_add, show j + 1 + (k - j) = k + 1 by omega]
  rw [score, aux, Finset.sum_range_succ, Finset.sum_eq_zero,
    zero_add, pivot_monic hp hl hn, one_mul] at he
  · exact (eq_neg_of_add_eq_zero_left he).symm
  intro i hi
  rw [pivot_lower hp hl (Finset.mem_range.mp hi), zero_mul]

private theorem recovered (h : Satisfies w p (k + 1) m M x) (hp : p < w) (hx : x k = 1)
    (hu : Agrees w p k (pivot w (k + 1) m M) U x) (ht : t ≤ k) :
    ∀ i ≤ k, k ≤ i + t → (fill w k (pivot w (k + 1) m M) U t i).atBit p = x i := by
  induction t with
  | zero =>
    intro i hi hki
    have he : i = k := by omega
    subst i
    rw [fill, ite_eq_left rfl, at_mark, mask_bit hp, ite_eq_left rfl, hx]
  | succ t ih =>
    intro i hi hki
    rw [fill]
    by_cases he : i = k - 1 - t
    · have hl : i < k := by omega
      rw [ite_eq_left he, ← he, at_select]
      split
      · rename_i hh
        rw [at_minus, at_total, ← unknown h hp hl (hit_bit.mp hh)]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun a ha => ?_)
        have hb := Finset.mem_range.mp ha
        rw [at_times, at_get, ih (by omega) _ (by omega) (by omega)]
      rename_i hh
      exact hu i hl (not_not.mp (mt hit_bit.mpr hh))
    rw [ite_eq_right he]
    exact ih (by omega) i hi (by omega)

theorem Satisfies.fill (h : Satisfies w p (k + 1) m M x) (hp : p < w) (hx : x k = 1)
    (hu : Agrees w p k (pivot w (k + 1) m M) U x) :
    ∀ i ≤ k, (DigitCheck.fill w k (pivot w (k + 1) m M) U k i).atBit p = x i :=
  fun i hi => recovered h hp hx hu le_rfl i hi (by omega)

end ConductorDescent.DigitCheck
