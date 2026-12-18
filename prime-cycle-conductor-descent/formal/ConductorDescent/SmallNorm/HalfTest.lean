module

public import ConductorDescent.SmallNorm.CosetWeights
import ConductorDescent.SmallNorm.Labels
import ConductorDescent.Interval.Realization
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Test
import Mathlib.GroupTheory.Sylow

/-!
# Summing the lags across an index-two subgroup

An occurrence test needs only the unordered split into two halves.
Summing all lags outside the subgroup counts every ordered pair of
letters on opposite halves once. The two corrections at each of
these lags give as many corrections as there are group elements.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u v

variable {I : Type u} {J : Type v} [Fintype I] [Fintype J] {r : ℕ}
  {R : Type*} [AddCommGroup R] {W : ℂ → R}

/-- The two halves each have r sites. -/
@[expose]
def Halves (r : ℕ) (s : I → Bool) : Prop :=
  (∑ i, if s i then 1 else 0) = r ∧ (∑ i, if s i then 0 else 1) = r

/-- Count ordered products across the two halves. -/
@[expose]
noncomputable def crossing (W : ℂ → R) (A : I → ℂ) (s : I → Bool) : R :=
  ∑ i, ∑ j, if s i = s j then 0 else W (A i * star (A j))

theorem Halves.transfer {s : I → Bool} (half : Halves r s)
    {A : I → ℂ} {B : J → ℂ} (eq : rowBag A = rowBag B) (W : ℂ → R) :
    ∃ t : J → Bool, Halves r t ∧ crossing W A s = crossing W B t := by
  obtain ⟨e, h⟩ := Interval.match_bags eq.symm
  refine ⟨s ∘ e, ⟨(Equiv.sum_comp e (fun i => if s i then 1 else 0)).trans half.1,
    (Equiv.sum_comp e (fun i => if s i then 0 else 1)).trans half.2⟩, ?_⟩
  rw [crossing, crossing, ← Equiv.sum_comp e]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e]
  simp only [Function.comp_apply, h]

variable {G : Type u} [Group G] [Fintype G] {k : ℕ} {A B : G → ℂ}

theorem halves_of_index_two (H : Subgroup G) (hc : Nat.card H = r)
    (size : Fintype.card G = 2 * r) :
    ∃ s : G → Bool, Halves r s ∧ s 1 = false ∧ ∀ x t, s x = s (x * t) ↔ s t = false := by
  classical
  let := Fintype.ofFinite (G ⧸ H)
  have pos : 0 < r := hc ▸ Nat.card_pos
  have two : Fintype.card (G ⧸ H) = Fintype.card Bool := by
    have h := H.card_eq_card_quotient_mul_card_subgroup
    rw [hc, Nat.card_eq_fintype_card, size, Nat.card_eq_fintype_card] at h
    exact (Nat.eq_of_mul_eq_mul_right pos h.symm).trans Fintype.card_bool.symm
  let e := Fintype.equivOfCardEq two
  let s := fun x : G => e (x : G ⧸ H) != e ((1 : G) : G ⧸ H)
  have sub (x : G) : s x = false ↔ x ∈ H := by
    simp [s, e.injective.eq_iff, QuotientGroup.eq]
  have count : (∑ x, if s x then 0 else 1) = r := by
    have point (x : G) : (if s x then 0 else 1 : ℕ) = if x ∈ H then 1 else 0 := by
      by_cases h : x ∈ H
      · simp [h, (sub x).mpr h]
      have ht : s x = true := Bool.eq_true_of_not_eq_false (mt (sub x).mp h)
      simp [h, ht]
    simp only [point, sum_boole, Nat.cast_id]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact hc
  have total : (∑ x, if s x then 1 else 0) + (∑ x, if s x then 0 else 1) = 2 * r := by
    have point (x : G) : (if s x then 1 else 0) + (if s x then 0 else 1) = 1 := by
      cases s x <;> simp
    rw [← sum_add_distrib]
    simp only [point, sum_const, card_univ, smul_eq_mul, mul_one, size]
  refine ⟨s, ⟨by omega, count⟩, (sub _).mpr H.one_mem, fun x t => ?_⟩
  have inj (a b c : Bool) : (a != c) = (b != c) ↔ a = b := by decide +revert
  rw [sub, show s x = s (x * t) ↔ _ from inj _ _ _]
  rw [e.injective.eq_iff, QuotientGroup.eq, inv_mul_cancel_left]

private theorem weighted_lag (test : CosetWeight W) (ho : Odd k)
    (pair : (A, B) ∈ legendrePairs k G)
    (left : (powerImage 105 (rowBag A)).card ≤ 2)
    (right : (powerImage 105 (rowBag B)).card ≤ 3) (t : G) (ne : t ≠ 1) :
    (∑ x, W (A x * star (A (x * t)))) + (∑ x, W (B x * star (B (x * t)))) +
      (W 1 + W 1) = 0 := by
  have row := Interval.corrected_row (P := (A, B)) pair.1 pair.2.1 t
  have h := test.vanish ho (letters_rowBag _ row) (Interval.corrected_zero pair ne)
    (lag_labels ho.pos pair.1 pair.2.1 left right t)
  rw [rowBag, Multiset.map_map] at h
  change (∑ x, W (correctedList A B t x)) = 0 at h
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at h
  change W 1 + (∑ x, W (A x * star (A (x * t)))) +
    (W 1 + ∑ x, W (B x * star (B (x * t)))) = 0 at h
  rwa [add_add_add_comm, add_comm (W 1 + W 1)] at h

theorem half_test (test : CosetWeight W) (ho : Odd k) (pair : (A, B) ∈ legendrePairs k G)
    (left : (powerImage 105 (rowBag A)).card ≤ 2)
    (right : (powerImage 105 (rowBag B)).card ≤ 3) {p a : ℕ} [Fact p.Prime]
    (size : Fintype.card G = 2 * p ^ a) :
    ∃ s : G → Bool, Halves (p ^ a) s ∧
      crossing W A s + crossing W B s + (p ^ a) • (W 1 + W 1) = 0 := by
  obtain ⟨H, h⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p (n := a)
    (by rw [Nat.card_eq_fintype_card, size]; exact dvd_mul_left _ _)
  obtain ⟨s, half, one, shift⟩ := halves_of_index_two H h size
  have count (U : G → ℂ) : crossing W U s =
      ∑ t, if s t then ∑ x, W (U x * star (U (x * t))) else 0 := by
    simp only [ite_sum_zero]
    rw [crossing, sum_comm (s := univ) (t := univ) (f := fun t x =>
      if s t = true then W (U x * star (U (x * t))) else 0)]
    refine sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft x)]
    apply sum_congr rfl
    intro t _
    change (if s x = s (x * t) then 0 else W (U x * star (U (x * t)))) = _
    simp only [shift]
    cases s t <;> simp
  refine ⟨s, half, ?_⟩
  rw [count, count, ← half.1, sum_smul, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_eq_zero
  intro t _
  by_cases val : s t = true
  · have ne : t ≠ 1 := by rintro rfl; simp [one] at val
    simpa [val] using weighted_lag test ho pair left right t ne
  simp [val]

end ConductorDescent.SmallNorm
