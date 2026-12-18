module

public import ConductorDescent.Applications.DigitTally

/-!
# Assigning values to the free coordinates

Distinct free columns have distinct running counts. Place
the supplied value at the corresponding position of a shorter
word. The compressed row for that column is a unit vector.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Place a one at the current free-coordinate index. -/
@[expose]
def unit (w d : ℕ) (P : ℕ → Lanes) (j : ℕ) : Lanes :=
  collect w (fun i => mark (tally w P j i)) d

/-- The given shortened vector records all free columns. -/
@[expose]
def Assigned (w p n : ℕ) (P : ℕ → Lanes) (x y : Word) : Prop :=
  ∀ j < n, coeff w p j (P j) = 0 → y (free w p P j) = x j

variable {w p n d j : ℕ} {P : ℕ → Lanes} {x y : Word}

theorem assign (w p n : ℕ) (P : ℕ → Lanes) (x : Word) :
    ∃ y, Assigned w p n P x y := by
  classical
  have h (i : ℕ) : ∃ z, ∀ j < n, coeff w p j (P j) = 0 → free w p P j = i → z = x j := by
    by_cases ht : ∃ k < n, coeff w p k (P k) = 0 ∧ free w p P k = i
    · obtain ⟨k, _, hk, rfl⟩ := ht
      refine ⟨x k, fun j _ hj he => ?_⟩
      rcases lt_trichotomy j k with hl | rfl | hl
      · exact ((free_lt hl hj).ne he).elim
      · rfl
      exact ((free_lt hl hk).ne he.symm).elim
    exact ⟨0, fun j hj he hi => (ht ⟨j, hj, he, hi⟩).elim⟩
  choose y hy using h
  exact ⟨y, fun j hj he => hy _ j hj he rfl⟩

theorem Assigned.unit (h : Assigned w p n P x y) (hp : p < w) (hf : free w p P n ≤ d)
    (hj : j < n) (hz : coeff w p j (P j) = 0) :
    score w p d (DigitCheck.unit w d P j) y = x j := by
  have ht : free w p P j < d := lt_of_lt_of_le (free_lt hj hz) hf
  have he (i : ℕ) (hi : i < d) :
      coeff w p i (DigitCheck.unit w d P j) = if free w p P j = i then 1 else 0 := by
    rw [DigitCheck.unit, coeff_collect hp hi, at_mark]
    by_cases hx : free w p P j = i
    · rw [ite_eq_left ((tally_bit hp).mpr hx), ite_eq_left hx]
    rw [ite_eq_right (mt (tally_bit hp).mp hx), ite_eq_right hx]
  rw [score, Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr ht)]
  · rw [he _ ht, ite_eq_left rfl, one_mul, h j hj hz]
  intro i hi hne
  rw [he i (Finset.mem_range.mp hi), ite_eq_right hne.symm, zero_mul]

end ConductorDescent.DigitCheck
