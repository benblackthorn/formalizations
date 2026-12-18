module

public import ConductorDescent.Interval.AssemblyBuild
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.SignedRows
import ConductorDescent.Interval.ShortRows

/-!
# Descent when the phased rows already use a prime alphabet
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary Assembly
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable [Group G]

/-- A signed pair has negative sums and lies in the required prime alphabet. -/
@[expose]
def Reached (k : ℕ) (A B : G → ℂ) : Prop :=
  ∃ r h : ℕ, r.Prime ∧ r ∣ k ∧ Fintype.card G + 1 = h * r ∧
    (A, B) ∈ normalizedPairs r G

/-- Transfer the conclusion on signed rows to arbitrary pairs. -/
theorem descent (ko : Odd k) (least : p = k.minFac) (hi : Fintype.card G + 1 ≤ 4 * p)
    (nonzero : ∀ {A B : G → ℂ}, (A, B) ∈ legendrePairs k G → rowSum A ≠ 0)
    (reach : ∀ {A B : G → ℂ}, (A, B) ∈ legendrePairs k G →
      (rowSum A = -1 ∨ rowSum A = 1) → (rowSum B = -1 ∨ rowSum B = 1) → Reached k A B) :
    (legendrePairs k G).Nonempty → Result k p G := by
  refine build ko least hi ?_ ?_
  · rintro ⟨A, B⟩ pair
    obtain ⟨a, ha, b, hb, good, l, r⟩ :=
      signed_pair ko pair (nonzero pair) (nonzero (swap_pair pair))
    obtain ⟨_, _, _, _, _, _, left, right⟩ := reach good l r
    exact ⟨a, ha, b, hb, good, left, right⟩
  rintro ⟨A, B⟩ ⟨pair, l, s⟩
  obtain ⟨r, h, rp, rd, len, use⟩ := reach pair (.inl l) (.inl s)
  exact ⟨r, h, rp, rd, ⟨(prime_inventory rp len use.1.1 l).2,
    (prime_inventory rp len use.1.2.1 s).2, prime_lag_cycles rp len use.1⟩,
    ⟨_, use.1⟩, fun _ => use⟩

end ConductorDescent.Interval.Small
