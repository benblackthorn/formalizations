module

public import ConductorDescent.SmallNorm.OddFive
import ConductorDescent.SmallNorm.SeventeenPunctured
import ConductorDescent.SmallNorm.SeventeenScore
import ConductorDescent.SmallNorm.FifthDifferences
import ConductorDescent.SmallNorm.InverseCounts
import ConductorDescent.SmallNorm.SingleTail

/-!
# The case of seventeen sites at least prime five

The literal companion forces constant seventh powers. All nonidentity
fifth differences must then occur three times in the first row at
every nonidentity lag. The punctured companion has already been
excluded by parity of the seventh-difference totals.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

private theorem exclude_literal (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G = 17) (pair : (A, B) ∈ legendrePairs k G)
    (l : Three k 5 5 7 (rowBag A)) {S : Finset (Fin 7)} (three : S.card = 3)
    {Y : Multiset ℂ} (r : Two k 7 7 Y) (eq : rowBag B = seventhBag S + Y) : False := by
  have rows := seventeen_literal ho least size pair l three r eq
  obtain ⟨same, all⟩ := literal_high ho.pos size pair.1 pair.2.1 rows l three r eq
  refine exclude_fifth_differences ho.pos size pair.1 rows.first ?_
  intro t ne z hz diff
  have count := score_high ho.pos size pair.1 pair.2.1 rows ne (all _ ne).ge hz diff
  rwa [away_count diff, same.empty ho.pos pair.2.1 diff, add_zero] at count

/-- Neither row of a Legendre pair of order seventeen can vanish
when the least prime factor of the alphabet is five. -/
theorem five_at_17 (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G = 17) (pair : (A, B) ∈ legendrePairs k G) :
    rowSum A ≠ 0 := by
  intro zero
  obtain ⟨_, a, ha, _, _, forms⟩ := odd_five_rows ho least (.inr size) pair zero
  have phased := phase_second ho.pos pair ha
  rcases forms with h | ⟨_, l, ⟨three, _, r, eq⟩ | ⟨four, _, hb, eq⟩⟩
  · omega
  · exact exclude_literal ho least size phased l three r eq
  exact exclude_punctured_seventeen ho least size phased l hb
    (by rw [Finset.card_compl, Fintype.card_fin]; omega) eq

end ConductorDescent.SmallNorm
