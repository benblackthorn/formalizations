module

public import ConductorDescent.Interval.TimeOutside
import ConductorDescent.Interval.TimeBins

/-!
# The lag count on the isolated thirteen label

In a bin of capacity seven the thirteen-cycle contributes
exactly one term when present. All other contributions
are full sevens.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

variable {k : ℕ} {X : Multiset ℂ} {L : List ℕ} {S T U : Finset ℂ} {c : ℂ}

theorem Packing.sparse (h : Packing k X L) (hk : 0 < k) (least : 7 = k.minFac)
    (size : L.sum = 56) (all : ∀ z ∈ X, z ^ 7 ∈ S) (few : S.card ≤ 25)
    (eleven : Band S 11 T) (thirteen : Band S 13 U)
    (hit : c ∈ U) (miss : c ∉ T) (cap : powerCount 7 c X ≤ 7) :
    powerCount 7 c X ≤ 1 ∨ powerCount 7 c X = 7 := by
  have select (r) (hr : r ∈ L) (dv : ¬r ∣ 7) (V) (line : Band S r V) : c ∈ V ↔ r = 13 := by
    obtain ⟨rp, rd, _⟩ := h.part hr
    have ne : r ≠ 7 := by rintro rfl; exact dv (dvd_refl _)
    rcases eleven.options few line rp (prime_low least rp rd ne) with rfl | rfl
    · rw [line.unique_with eleven thirteen rp (by decide) (by decide) (by omega)]
      exact iff_of_false miss (by decide)
    rw [line.unique thirteen (by omega)]
    exact iff_of_true hit rfl
  obtain ⟨i, j, eq⟩ := h.bin hk (by decide : 7 ∣ 91) (by decide : ¬13 ∣ 7) all select
  have := h.at_most_one hk least size all few eleven
  by_cases zero : i = 0 <;> omega

end ConductorDescent.Interval.Time
