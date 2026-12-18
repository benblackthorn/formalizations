module

public import ConductorDescent.Applications.DigitSubstitute
public import ConductorDescent.Applications.DigitFree

/-!
# Linear parametrization by back substitution

The last t coordinates have been recovered after t steps.
A pivot uses previously recovered rows and a free column
uses its unit vector. Every homogeneous solution occurs in
the resulting parametrization.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Recover the last t coordinates as linear forms on d parameters. -/
@[expose]
def back (w n d : ℕ) (P : ℕ → Lanes) : ℕ → ℕ → Lanes
  | 0, _ => blank
  | t + 1, i =>
    let j := n - 1 - t
    let f := back w n d P t
    if i = j then
      select (repeatBits w d (hit w P j))
        (substitute w n d (P j) f) (unit w d P j)
    else f i

/-- The final rows parametrizing every homogeneous solution. -/
@[expose]
def basis (w n m d : ℕ) (M : ℕ → Lanes) : ℕ → Lanes :=
  back w n d (pivot w n m M) n

variable {w p n m d t : ℕ} {M : ℕ → Lanes} {x y : Word}

theorem back_score (h : Satisfies w p n m M x) (hp : p < w)
    (hd : free w p (pivot w n m M) n ≤ d)
    (hy : Assigned w p n (pivot w n m M) x y) (ht : t ≤ n) :
    ∀ i < n, score w p d (back w n d (pivot w n m M) t i) y =
      if i + t < n then 0 else x i := by
  induction t with
  | zero =>
    intro i hi
    rw [back, score_blank, Nat.add_zero, ite_eq_left hi]
  | succ t ih =>
    intro i hi
    let j := n - 1 - t
    have hj : j < n := by unfold j; omega
    rw [back]
    by_cases he : i = n - 1 - t
    · rw [ite_eq_left he, ite_eq_right (show ¬i + (t + 1) < n by omega), score_select hp,
        show n - 1 - t = i from he.symm]
      split
      · rename_i hh
        apply h.substitute hp hi (hit_bit.mp hh)
        intro l hl
        rw [ih (by omega) l hl]
        split <;> split <;> first | rfl | omega
      rename_i hh
      exact hy.unit hp hd hi (not_not.mp (mt hit_bit.mpr hh))
    rw [ite_eq_right he, ih (by omega) i hi]
    split <;> split <;> first | rfl | omega

theorem Satisfies.parametrize (h : Satisfies w p n m M x) (hp : p < w)
    (hd : free w p (pivot w n m M) n ≤ d) :
    ∃ y, ∀ i < n, x i = score w p d (basis w n m d M i) y := by
  obtain ⟨y, hy⟩ := assign w p n (pivot w n m M) x
  refine ⟨y, fun i hi => ?_⟩
  rw [basis, back_score h hp hd hy le_rfl i hi, ite_eq_right (by omega)]

theorem Satisfies.parametrize_checked (h : Satisfies w p n m M x) (hp : p < w)
    (hd : (tally w (pivot w n m M) n d).testBit p = true) :
    ∃ y, ∀ i < n, x i = score w p d (basis w n m d M i) y :=
  h.parametrize hp ((tally_bit hp).mp hd).le

end ConductorDescent.DigitCheck
