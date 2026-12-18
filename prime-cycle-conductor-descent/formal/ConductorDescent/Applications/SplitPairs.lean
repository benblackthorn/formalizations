module

import ConductorDescent.Interval.Realization
public import ConductorDescent.Statements.Cycles
import ConductorDescent.Applications.RootPowers
import ConductorDescent.Applications.VanishingLists
import ConductorDescent.Boundary.Roots
import Mathlib.Analysis.Complex.Basic

/-!
# Pentagons and normalized pairs

A system of pentagons gives all the complex sum equations, with no
alphabet hypothesis. For a power of five the converse follows from
cyclotomic divisibility.
-/

public section

namespace ConductorDescent

variable {G : Type*}

/-- The two rows and the corrected lags split into pentagons, with one
correction for each row. -/
@[expose]
def SplitPair [Group G] (r : ℕ) (A B : G → ℂ) : Prop :=
  (∀ x, ‖A x‖ = 1) ∧ (∀ x, ‖B x‖ = 1) ∧
    SplitsIntoCycles r 5 (completedRow A) ∧ SplitsIntoCycles r 5 (completedRow B) ∧
    ∀ t, t ≠ 1 → SplitsIntoCycles (2 * r) 5 (correctedList A B t)

variable {r : ℕ}

private theorem pentagons_sum {ι : Type*} [Fintype ι] {W : ι → ℂ}
    (h : SplitsIntoCycles r 5 W) : ∑ x, W x = 0 := by
  obtain ⟨c, _, f, hf⟩ := h
  have hζ := Boundary.root_primitive 5 (by decide)
  obtain ⟨b, hb⟩ := Interval.index_roots hζ
  let e := (Equiv.prodCongr (Equiv.refl (Fin r)) b).trans f
  have hw (i j) : W (e (i, j)) = c i * Boundary.root 5 ^ j.val := by
    change W (f (i, b j)) = _
    rw [hf, hb]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp_rw [hw]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => Boundary.root 5 ^ j),
    hζ.geom_sum_eq_zero (by decide), mul_zero]

variable [Fintype G] {A B : G → ℂ}

private theorem completed_sum_of_split {W : G → ℂ}
    (h : SplitsIntoCycles r 5 (completedRow W)) : rowSum W = -1 := by
  have hs := pentagons_sum h
  rw [Fintype.sum_option] at hs
  exact eq_neg_of_add_eq_zero_right hs

variable [Group G]

/-- A split pair in any specified alphabet satisfies its normalized equations. -/
theorem SplitPair.normalized (h : SplitPair r A B) {k : ℕ}
    (ha : IsRow k A) (hb : IsRow k B) : (A, B) ∈ normalizedPairs k G := by
  refine ⟨⟨ha, hb, ?_⟩, completed_sum_of_split h.2.2.1,
    completed_sum_of_split h.2.2.2.1⟩
  intro t ht
  have hs := pentagons_sum (h.2.2.2.2 t ht)
  simp only [Fintype.sum_sum_type, Fintype.sum_option] at hs
  change 1 + autocorrelation A t + (1 + autocorrelation B t) = 0 at hs
  rw [add_add_add_comm, one_add_one_eq_two] at hs
  exact eq_neg_of_add_eq_zero_right hs

/-- A normalized pair over a positive power of five has the indicated
partitions on all its completed lists. -/
theorem split_of_normalized {n : ℕ} (hc : Fintype.card G + 1 = r * 5)
    (h : (A, B) ∈ normalizedPairs (5 ^ (n + 1)) G) : SplitPair r A B := by
  have hp : 5 ^ (n + 1) ≠ 0 := pow_ne_zero _ (by decide)
  have hr : Fintype.card (Option G) = r * 5 := by rwa [Fintype.card_option]
  refine ⟨fun x => Complex.norm_eq_one_of_pow_eq_one (h.1.1 x) hp,
    fun x => Complex.norm_eq_one_of_pow_eq_one (h.1.2.1 x) hp,
    splits_of_prime_power_sum Nat.prime_five (completed_alphabet h.1.1) (completed_sum h.2.1) hr,
    splits_of_prime_power_sum Nat.prime_five (completed_alphabet h.1.2.1) (completed_sum h.2.2) hr,
    fun t ht => ?_⟩
  apply splits_of_prime_power_sum Nat.prime_five (corrected_alphabet h.1 t) (corrected_sum h.1 ht)
  rw [Fintype.card_sum, hr, mul_assoc, two_mul]

end ConductorDescent
