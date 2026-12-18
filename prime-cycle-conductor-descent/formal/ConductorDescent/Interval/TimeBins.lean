module

public import ConductorDescent.Interval.TimeLines
import ConductorDescent.SmallNorm.OutsideLabels

/-!
# The count of a selected outside label

Exactly one term comes from every selected outside cycle.
A different outside cycle is required to miss that label.
Contributions from collapsed cycles are multiples of their
full prime lengths.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

open SmallNorm

variable {k q r m : ℕ} {X : Multiset ℂ} {L : List ℕ} {S : Finset ℂ} {a c : ℂ}

private theorem collapsed (rp : r.Prime) (dv : r ∣ m) (divides : m ∣ 91) (a c : ℂ) :
    ∃ i j : ℕ, powerCount m c (cycleBag r a) = 7 * i + 13 * j := by
  rcases count_collapsed rp dv a c with zero | full
  · exact ⟨0, 0, zero⟩
  rcases rp.dvd_mul.mp (show r ∣ 7 * 13 from dv.trans divides) with u | u
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq rp (by decide)).mp u
    exact ⟨1, 0, full⟩
  obtain rfl := (Nat.prime_dvd_prime_iff_eq rp (by decide)).mp u
  exact ⟨0, 1, full⟩

theorem Packing.bin (h : Packing k X L) (hk : 0 < k) (divides : m ∣ 91) (outside : ¬q ∣ m)
    (all : ∀ z ∈ X, z ^ m ∈ S)
    (select : ∀ r ∈ L, ¬ r ∣ m → ∀ U, Band S r U → (c ∈ U ↔ r = q)) :
    ∃ i j : ℕ, powerCount m c X = L.count q + 7 * i + 13 * j := by
  induction h with
  | nil => exact ⟨0, 0, by simp [powerCount]⟩
  | @cons r a X L rp _ ha _ ih =>
    obtain ⟨i, j, eq⟩ := ih (fun z hz => all z (Multiset.mem_add.mpr (.inr hz)))
      (fun s hs => select s (List.mem_cons_of_mem _ hs))
    simp only [powerCount_add, eq, List.count_cons, beq_iff_eq]
    by_cases dv : r ∣ m
    · obtain ⟨x, y, term⟩ := collapsed rp dv divides a c
      have diff : r ≠ q := by rintro rfl; exact outside dv
      rw [ite_eq_right diff]
      exact ⟨i + x, j + y, by omega⟩
    have cop := rp.coprime_iff_not_dvd.mpr dv
    have pick := select r (by simp) dv _ (Time.band hk.ne' rp cop ha le_self_add all)
    by_cases same : r = q
    · rw [count_projected hk ha rp cop (pick.mpr same), ite_eq_left same]
      exact ⟨i, j, by omega⟩
    have zero : powerCount m c (cycleBag r a) = 0 :=
      Multiset.count_eq_zero.mpr (fun mem => same (pick.mp (Multiset.mem_toFinset.mpr mem)))
    rw [zero, ite_eq_right same]
    exact ⟨i, j, by omega⟩

end ConductorDescent.Interval.Time
