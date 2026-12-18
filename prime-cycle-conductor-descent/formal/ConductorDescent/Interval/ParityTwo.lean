module

public import ConductorDescent.Interval.ParityPositive
import ConductorDescent.Interval.GramCases

/-!
# Two odd slots in each row

Apply the crossing factorization to the remaining positive splits.
The one-row case was already ruled out by reflection and the
analysis of opposite odd heights.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

open Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Group G] [Fintype G]
  {P : OrderedRows G} {U : SiteHeights G} {a b : Fin 3 → ℤ}

private theorem ordered (pp : p.Prime) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1) (ft : FeitThompson G)
    (l : CycleHeights p P.1 U.1 a) (r : CycleHeights p P.2 U.2 b)
    (nz : ¬ ((∀ i, (2 : ℤ) ∣ a i) ∧ (∀ i, (2 : ℤ) ∣ b i)))
    (pres : PreservesPooledLags P U)
    (order : (oddSites a).card ≤ (oddSites b).card) :
    (oddSites a).card = 2 ∧ (oddSites b).card = 2 := by
  have cases := parity_cases pp (by omega) n l r nz pres order
  have pos := parity_positive pp (by omega) n ft l r nz pres
  have dv := parity_dvd pp (by omega) l r pres
  have x := odd_card pp.pos l
  have y := odd_card pp.pos r
  have odd := pp.odd_of_ne_two (by omega)
  dsimp only at cases
  rcases cases with h | ⟨one, one' | two⟩ | ⟨two, two' | three⟩
  · omega
  · exact (Gram.no_symmetric (by omega) (.inr ⟨by omega, n⟩)
      (by rw [x, one, one_mul]) (by rw [y, one', one_mul]) dv).elim
  · exact (Gram.no_asymmetric lo n odd
      (.inl ⟨by rw [x, one, one_mul], by rw [y, two]⟩) dv).elim
  · exact ⟨two, two'⟩
  · exact (Gram.no_asymmetric lo n odd
      (.inr ⟨by rw [x, two], by rw [y, three]⟩) dv).elim

/-- Every integral rephasing nonzero modulo two has exactly two
odd-height cycles in each row. -/
theorem parity_two (pp : p.Prime) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1) (ft : FeitThompson G)
    (l : CycleHeights p P.1 U.1 a) (r : CycleHeights p P.2 U.2 b)
    (nz : ¬ ((∀ i, (2 : ℤ) ∣ a i) ∧ (∀ i, (2 : ℤ) ∣ b i)))
    (pres : PreservesPooledLags P U) :
    (oddSites a).card = 2 ∧ (oddSites b).card = 2 := by
  rcases le_total (oddSites a).card (oddSites b).card with ab | ba
  · exact ordered pp lo n ft l r nz pres ab
  exact (ordered (P := P.swap) (U := U.swap) pp lo n ft
    r l (fun h => nz h.symm) (swap_preserves pres) ba).symm

end ConductorDescent.Interval
