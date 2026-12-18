module

public import ConductorDescent.Applications.QuarterTerm

/-!
# Using the symmetry of the real coefficients

The two orders of a pair of distinct slots contribute equally.
A diagonal slot always contributes the weight at zero. Thus
only 66 off-diagonal terms are needed per column.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Grid

private theorem triangle (f : ℕ → ℕ → ℕ) (z : ℕ)
    (hd : ∀ i, f i i = z) (hs : ∀ i j, f i j = f j i) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f i j) =
      n*z + 2*∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, f i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : ∑ i ∈ Finset.range n, f i n = ∑ i ∈ Finset.range n, f n i :=
      Finset.sum_congr rfl fun i _ => hs i n
    simp_rw [Finset.sum_range_succ _ n]
    rw [Finset.sum_add_distrib, ih, ha, hd]
    ring

theorem raw_triangle (x j a : ℕ) :
    raw evenWeight x j j a a =
      12 * evenWeight 0 +
        2 * total (fun i =>
          total (fun r => term (coefficient evenWeight x j j i r) a a i r) i) 12 := by
  let f (i r : ℕ) := term (coefficient evenWeight x j j i r) a a i r
  have hd (i : ℕ) : f i i = evenWeight 0 := by
    simp [f, term, coefficient_eq]
  have hs (i r : ℕ) : f i r = f r i := by
    have hw := symmetric (label x j i - label x j r)
    rw [neg_sub] at hw
    simp only [f, term, coefficient_eq, hw, eq_comm]
  simp only [raw, total_eq]
  exact triangle f _ hd hs 12

end ConductorDescent.Pentagon.Quarter
