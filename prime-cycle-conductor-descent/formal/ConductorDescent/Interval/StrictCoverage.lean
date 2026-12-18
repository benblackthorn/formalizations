module

public import ConductorDescent.Interval.TimePowers

/-!
# Coverage with a bounded number of exceptions

After taking an arbitrary power, the mass on a list of labels
is counted with multiplicities. A cycle with prime length not
dividing the power contributes at most one to each label.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k p q m c e : ℕ} {D : Finset ℂ} {X Y : Multiset ℂ} {L : List ℕ}

/-- The number of entries whose mth power lies in D. -/
@[expose]
noncomputable def mass (m : ℕ) (D : Finset ℂ) (X : Multiset ℂ) : ℕ :=
  ∑ z ∈ D, powerCount m z X

/-- All but e occurrences have mth powers among at most c labels. -/
@[expose]
def Cover (m c e : ℕ) (X : Multiset ℂ) : Prop :=
  ∃ D : Finset ℂ, D.card ≤ c ∧ X.card ≤ mass m D X + e

theorem mass_add (m : ℕ) (D : Finset ℂ) (X Y : Multiset ℂ) :
    mass m D (X + Y) = mass m D X + mass m D Y := by
  simp only [mass, powerCount_add, sum_add_distrib]

theorem mass_le (m : ℕ) (D : Finset ℂ) (X : Multiset ℂ) : mass m D X ≤ X.card := by
  let S := D ∪ powerImage m X
  have total : mass m S X = X.card := by
    unfold mass powerCount
    rw [Multiset.sum_count_eq_card, Multiset.card_map]
    exact fun z hz => mem_union.mpr (.inr (Multiset.mem_toFinset.mpr hz))
  exact (sum_le_sum_of_subset (f := fun z => powerCount m z X)
    (subset_union_left (s₁ := D) (s₂ := powerImage m X))).trans_eq total

theorem cover_image (small : (powerImage m X).card ≤ c) : Cover m c e X := by
  refine ⟨_, small, ?_⟩
  simp only [mass, powerImage, powerCount, Multiset.toFinset_sum_count_eq, Multiset.card_map,
    Nat.le_add_right]

theorem Cover.sub (h : Cover m c e X) (sub : Y ≤ X) : Cover m c e Y := by
  obtain ⟨D, size, total⟩ := h
  obtain ⟨Z, rfl⟩ := exists_add_of_le sub
  rw [Multiset.card_add, mass_add] at total
  exact ⟨D, size, by have := mass_le m D Z; omega⟩

theorem mass_cycle (hk : k ≠ 0) {a : ℂ} (ha : a ∈ roots k) (qp : q.Prime)
    (qd : q ∣ k) (nd : ¬ q ∣ m) (D : Finset ℂ) : mass m D (cycleBag q a) ≤ D.card := by
  have h : Packing k (cycleBag q a + 0) [q] := .cons qp qd ha .nil
  have low (z : ℂ) : powerCount m z (cycleBag q a) ≤ 1 := by
    simpa using h.power_le hk (by simpa using nd : ∀ l ∈ [q], ¬ l ∣ m) z
  simpa only [mass, sum_const, smul_eq_mul, mul_one] using
    (sum_le_sum (s := D) fun z _ => low z)

theorem Cover.limit (h : Cover m c e X) (hk : k ≠ 0)
    (pack : Packing k X L) (mem : q ∈ L) : q ∣ m ∨ q ≤ c + e := by
  obtain ⟨qp, qd, a, ha, sub⟩ := pack.part mem
  by_cases d : q ∣ m
  · exact .inl d
  obtain ⟨D, size, total⟩ := h.sub sub
  rw [card_cycleBag] at total
  exact .inr (total.trans (Nat.add_le_add_right ((mass_cycle hk ha qp qd d D).trans size) e))

end ConductorDescent.Interval.Strict
