module

public import ConductorDescent.SmallNorm.Agreements
public import ConductorDescent.SmallNorm.PowerPeriods
import ConductorDescent.SmallNorm.OutsideLabels

/-!
# Multiplicities for two labels

Count the projected letters of a full cycle and the agreements of
a row with a distinguished repeated label. For a row using just two
labels, disagreements have even cardinality at every shift.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k p m : ℕ} {G : Type u} [Fintype G] {A : G → ℂ} {X : Multiset ℂ} {a b : ℂ}

theorem count_coprime (hk : 0 < k) (ha : a ∈ roots k)
    (pp : p.Prime) (cop : p.Coprime m) (c : ℂ) :
    powerCount m c (cycleBag p a) = if c ^ p = (a ^ m) ^ p then 1 else 0 := by
  split
  · rename_i eq
    exact count_projected hk ha pp cop ((projected_member hk ha pp cop).mpr eq)
  rename_i ne
  exact Multiset.count_eq_zero.mpr fun h =>
    ne ((projected_member hk ha pp cop).mp (Multiset.mem_toFinset.mpr h))

theorem count_full (pp : p.Prime) (dv : p ∣ m) (a c : ℂ) :
    powerCount m c (cycleBag p a) = if a ^ m = c then p else 0 := by
  rw [powerCount, cycle_repeat pp dv, Multiset.count_replicate]

theorem agreements_min {d : ℕ} (low : ∀ z ∈ X, d ≤ powerCount m (z ^ m) X) :
    X.card * d ≤ agreements m X := by
  have eq : (X.map fun _ => d).sum = X.card * d := by simp [Multiset.map_const']
  rw [← eq]
  exact Multiset.sum_map_le_sum_map _ _ low

theorem agreements_one_label (m : ℕ) (a : ℂ) (A : G → ℂ) :
    Fintype.card G + powerCount m a (rowBag A) * (powerCount m a (rowBag A) - 1) ≤
      agreements m (rowBag A) := by
  let c := powerCount m a (rowBag A)
  have lower (x : G) :
      1 + (if A x ^ m = a then 1 else 0) * (c - 1) ≤ powerCount m (A x ^ m) (rowBag A) := by
    have pos : 0 < powerCount m (A x ^ m) (rowBag A) :=
      Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem A
        (mem_univ_val _)))
    by_cases eq : A x ^ m = a
    · rw [ite_eq_left eq, one_mul, eq]
      rw [eq] at pos
      unfold c
      omega
    rw [ite_eq_right eq, zero_mul, add_zero]
    exact pos
  have total := sum_le_sum (s := univ) fun x _ => lower x
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one, ← sum_mul,
    ← powerCount_row] at total
  rw [agreements, rowBag, Multiset.map_map]
  exact total

variable [Group G]

theorem two_labels (hk : 0 < k) (row : IsRow k A)
    (colors : ∀ x, A x ^ m = a ∨ A x ^ m = b) (t : G) :
    powerCount m 1 (products t A) % 2 = Fintype.card G % 2 := by
  let f := fun x => if A x ^ m = a then 1 else 0
  let g := fun x => if A x ^ m = A (x * t) ^ m then 1 else 0
  have point (x : G) : g x + f x + f (x * t) = 1 + 2 * (f x * f (x * t)) := by
    by_cases e : A x ^ m = A (x * t) ^ m
    · simp only [f, g, e, ite_true]
      split <;> decide
    have h := colors x
    have i := colors (x * t)
    simp only [f, g, ite_eq_right e]
    split <;> split <;> first | decide | grind
  have sum := sum_congr (s₁ := univ) rfl (fun x _ => point x)
  have shift : (∑ x, f (x * t)) = ∑ x, f x := Equiv.sum_comp (Equiv.mulRight t) f
  rw [sum_add_distrib, sum_add_distrib, shift, sum_add_distrib, sum_const, card_univ,
    smul_eq_mul, mul_one, ← mul_sum] at sum
  rw [power_matches hk row, card_filter]
  change (∑ x, g x) % 2 = _
  omega

end ConductorDescent.SmallNorm
