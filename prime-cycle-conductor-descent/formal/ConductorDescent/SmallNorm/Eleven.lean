module

public import ConductorDescent.SmallNorm.ThirdRows
import ConductorDescent.SmallNorm.AgreementClosure
import ConductorDescent.SmallNorm.ElevenTerminal
import ConductorDescent.SmallNorm.FifthAgreements
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Nonvanishing at order eleven

In the case of fifteenth roots, shifts with the higher agreement
count are closed under multiplication except possibly at the
identity. Thus the nonidentity shifts are uniform. Neither of their
possible totals matches the population bounds. The other case was
excluded by the heptad time equations and lag tests.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {G : Type u} [Group G] [Fintype G] {k : ℕ} {A B : G → ℂ}

namespace Time.Eleven

private theorem uniform (hk : 0 < k) (size : Fintype.card G = 11)
    (hA : IsRow k A) (hB : IsRow k B) (s : G → ℕ)
    (eq : ∀ t, s t = 2 + powerCount 5 1 (products t A) + powerCount 5 1 (products t B))
    (choices : ∀ t, t ≠ 1 → s t = 8 ∨ s t = 18) :
    (∀ t, t ≠ 1 → s t = 8) ∨ (∀ t, t ≠ 1 → s t = 18) := by
  by_cases any : ∃ t, t ≠ 1 ∧ s t = 18
  swap
  · exact .inl (fun t ne => (choices t ne).resolve_right (fun h => any ⟨t, ne, h⟩))
  right
  obtain ⟨t, ne, high⟩ := any
  let D := univ.filter fun i => 18 ≤ s i
  have mem : t ∈ D := mem_filter.mpr ⟨mem_univ _, high.ge⟩
  have closed (x) (hx : x ∈ D) : x * t ∈ D := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_cases e : x * t = 1
    · rw [e, eq, power_matches hk hA, power_matches hk hB]
      simp [size]
    have low : 18 ≤ s x := (mem_filter.mp hx).2
    have limit := choices _ e
    have l := agreements_triangle (m := 5) hk hA x t
    have r := agreements_triangle (m := 5) hk hB x t
    simp only [eq] at low high limit ⊢
    omega
  have dv := stable_card D closed
  rw [full_order (by rw [size]; decide) ne] at dv
  have all : D = univ := eq_of_subset_of_card_le (subset_univ _)
    (card_univ.trans_le (Nat.le_of_dvd (card_pos.mpr ⟨_, mem⟩) dv))
  intro x diff
  have cap : 18 ≤ s x :=
    (mem_filter.mp (show x ∈ D by rw [all]; exact mem_univ _)).2
  have := choices x diff
  omega

private theorem fifteen_excluded (ho : Odd k) (size : Fintype.card G = 11)
    (pair : (A, B) ∈ legendrePairs k G) (first : Three k 3 3 5 (rowBag A))
    (second : IsRow 15 B) : False := by
  classical
  have fixed := fifteen_confined ho size pair first second
  obtain ⟨l, z, many⟩ := first_agreements ho.pos size fixed first
  obtain ⟨r, lim⟩ := second_agreements size second
  let s (t) := powerCount 5 1 (rowBag (correctedList A B t))
  have hA : IsRow k A := pair.1
  have hB : IsRow k B := pair.2.1
  have total : ∑ t, s t =
      2 * Fintype.card G + agreements 5 (rowBag A) + agreements 5 (rowBag B) := by
    simp only [s, corrected_count, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
      agreement_total ho.pos hA, agreement_total ho.pos hB, Nat.mul_comm (Fintype.card G) 2]
  have base : s 1 = 24 := by
    rw [show s 1 = _ from corrected_count 5 A B 1, power_matches ho.pos hA,
      power_matches ho.pos hB]
    simp [size]
  have all := uniform ho.pos size hA hB s (corrected_count _ _ _)
    (lag_counts ho.pos size pair fixed second many)
  rw [← sum_erase_add _ _ (mem_univ 1), size, base, l] at total
  rcases all with h | h <;>
    rw [sum_congr rfl (fun t ht => h t (mem_erase.mp ht).1), sum_const,
      card_erase_of_mem (mem_univ _), card_univ, size, smul_eq_mul] at total <;> omega

end Time.Eleven

/-- Neither row can vanish when the alphabet has least prime three
and the indexing group has order eleven. -/
theorem three_at_11 (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 11)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  intro zero
  have first : Three k 3 3 5 (rowBag A) := by
    rcases third_row ho least size.le pair zero with ⟨_, _⟩ | ⟨_, _⟩ |
      ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, shape⟩
    all_goals omega
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : IsCyclic G := isCyclic_of_prime_card (Nat.card_eq_fintype_card.trans size)
  let : CommGroup G := IsCyclic.commGroup
  obtain ⟨C, other, forms⟩ := Time.Eleven.reduction ho
    (least.symm ▸ Nat.minFac_dvd _) size pair zero
  rcases forms with base | ⟨_, _, h, live, _, sys, word⟩
  · exact Time.Eleven.fifteen_excluded ho size other first base
  exact Time.Eleven.heptad_excluded ho size other first h live sys word

end ConductorDescent.SmallNorm
