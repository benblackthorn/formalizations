module

public import ConductorDescent.Applications.TwinTrials

/-!
# The free count depends only on the field matrix

Elimination selects its pivots separately at each bit
position. Equal coefficients at two positions, even in
different batches, give the same free count.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

variable {w p v q n m : ℕ} {A B : ℕ → Lanes}

/-- The field matrices at the two bit positions agree. -/
@[expose]
def Agree (w p v q n m : ℕ) (A B : ℕ → Lanes) : Prop :=
  ∀ i < m, ∀ j < n, coeff w p j (A i) = coeff v q j (B i)

private theorem selected (hp : p < w) (hq : q < v) (he : Agree w p v q n m A B)
    (j : ℕ) (hj : j < n) {l : ℕ} (hl : l < n) :
    coeff w p l (DigitCheck.chosen w n A j m) = coeff v q l (DigitCheck.chosen v n B j m) := by
  induction m with
  | zero => rw [DigitCheck.chosen, DigitCheck.chosen, coeff, coeff, at_blank, at_blank]
  | succ m ih =>
    rw [chosen_coeff hp hl, chosen_coeff hq hl, he m (by omega) _ hl,
      ih (fun i hi => he i (by omega))]
    rw [he m (by omega) _ hj]

private theorem pivot_entry (hp : p < w) (hq : q < v) (he : Agree w p v q n m A B)
    {j l : ℕ} (hj : j < n) (hl : l < n) :
    coeff w p l (pivot w n m A j) = coeff v q l (pivot v n m B j) := by
  have step (k : ℕ) (hk : k ≤ n) :
      Agree w p v q n m (clear w n m A k) (clear v n m B k) := by
    induction k with
    | zero => exact he
    | succ k ih =>
      have h := ih (by omega)
      intro i hi t ht
      rw [clear_coeff hp ht, clear_coeff hq ht, h i hi t ht, h i hi k hk]
      rw [pivot, pivot, normal_coeff hp ht, normal_coeff hq ht,
        selected hp hq h k hk hk, selected hp hq h k hk ht]
  have h := step j hj.le
  rw [pivot, pivot, normal_coeff hp hl, normal_coeff hq hl,
    selected hp hq h j hj hj, selected hp hq h j hj hl]

theorem Agree.count (he : Agree w p v q n m A B) (hp : p < w) (hq : q < v) :
    free w p (pivot w n m A) n = free v q (pivot v n m B) n := by
  rw [free, free]
  congr 1
  exact Finset.filter_congr fun j hj => by
    rw [pivot_entry hp hq he (Finset.mem_range.mp hj) (Finset.mem_range.mp hj)]

end ConductorDescent.Twin
