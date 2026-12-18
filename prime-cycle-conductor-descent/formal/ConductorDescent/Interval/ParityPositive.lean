module

public import ConductorDescent.Interval.OddReflections
import ConductorDescent.Interval.OddTerms
public import ConductorDescent.Interval.ParityCases
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Neither parity support can vanish alone

Eliminate the last one-row candidate. Reflection excludes the
nonopposite case and the partial-overlap argument rules out the
opposite case. This step needs only the specified odd-order theorem.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

open Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Group G] [Fintype G]
  {P : OrderedRows G} {U : SiteHeights G} {a b : Fin 3 → ℤ}

private theorem one_empty (pp : p.Prime) (lo : 3 ≤ p)
    (n : Fintype.card G = 4 * p - 1) (ft : FeitThompson G)
    {A B : Slots p (Fin 3) G}
    (pres : PreservesPooledLags (A.letter, B.letter) (A.lift a, B.lift b))
    (two : (oddSites a).card = 2) (empty : (oddSites b).card = 0) : False := by
  have z := odd_card pp.pos (B.lifting b)
  rw [empty, zero_mul] at z
  have dvd (t : G) : p ∣ cross (oddSites (A.lift a)) t := by
    have zero : cross (oddSites (B.lift b)) t = 0 := by
      have := cross_bound (oddSites (B.lift b)) t
      omega
    have h := parity_dvd pp lo (A.lifting a) (B.lifting b) pres t
    change p ∣ cross (oddSites (A.lift a)) t + cross (oddSites (B.lift b)) t at h
    rwa [zero, Nat.add_zero] at h
  obtain ⟨i, j, ne, labels⟩ := card_eq_two.mp two
  by_cases opp : a i = -a j
  · exact Slots.no_opposite pp lo n empty ne labels (by omega) (Slots.divisible pp pres) dvd
  obtain ⟨Q, _, _, _, π, onto⟩ := abelian_projection pp.two_le n ft
  have size := odd_card pp.pos (A.lifting a)
  rw [two] at size
  have sum := Slots.colour_sum π pp pres empty ne labels opp
  obtain ⟨c, reflection⟩ := Slots.reflected π pp.pos ne labels sum
  exact no_reflection pp n size dvd onto c reflection

private theorem positive_second (pp : p.Prime) (lo : 3 ≤ p)
    (n : Fintype.card G = 4 * p - 1) (ft : FeitThompson G)
    (l : CycleHeights p P.1 U.1 a) (r : CycleHeights p P.2 U.2 b)
    (nz : ¬ ((∀ i, (2 : ℤ) ∣ a i) ∧ (∀ i, (2 : ℤ) ∣ b i)))
    (pres : PreservesPooledLags P U) :
    0 < (oddSites b).card := by
  by_contra! bad
  have empty := Nat.eq_zero_of_le_zero bad
  have cases := parity_cases (P := P.swap) (U := U.swap) pp lo n
    r l (fun h => nz h.symm) (swap_preserves pres) (by omega)
  dsimp only at cases
  obtain ⟨A, al, ah⟩ := Slots.of_heights l
  obtain ⟨B, bl, bh⟩ := Slots.of_heights r
  have hp : (A.letter, B.letter) = P := Prod.ext al bl
  have hu : (A.lift a, B.lift b) = U := Prod.ext ah bh
  rw [← hp] at pres
  rw [← hu] at pres
  exact one_empty pp lo n ft pres (by omega) empty

/-- Both rows have odd heights whenever at least one does. -/
theorem parity_positive (pp : p.Prime) (lo : 3 ≤ p)
    (n : Fintype.card G = 4 * p - 1) (ft : FeitThompson G)
    (l : CycleHeights p P.1 U.1 a) (r : CycleHeights p P.2 U.2 b)
    (nz : ¬ ((∀ i, (2 : ℤ) ∣ a i) ∧ (∀ i, (2 : ℤ) ∣ b i)))
    (pres : PreservesPooledLags P U) :
    0 < (oddSites a).card ∧ 0 < (oddSites b).card :=
  ⟨positive_second (P := P.swap) (U := U.swap) pp lo n ft
    r l (fun h => nz h.symm) (swap_preserves pres),
    positive_second pp lo n ft l r nz pres⟩

end ConductorDescent.Interval
