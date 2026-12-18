module

public import ConductorDescent.SmallNorm.SeventeenRows
import ConductorDescent.SmallNorm.SeventeenScore
import ConductorDescent.SmallNorm.PunctureParity
import ConductorDescent.SmallNorm.InverseCounts

/-!
# The punctured companion is impossible at seventeen

Low seventh-power agreement forces symmetry of the fifth-power
counts at each shift. The total at a fixed nonidentity seventh root
is then even. Counting the same products from the inventories gives
an odd total at a root avoiding the two pentagon ratios.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {S : Finset (Fin 7)} {b : ℂ}

theorem exclude_punctured_seventeen (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G = 17) (pair : (A, B) ∈ legendrePairs k G)
    (l : Three k 5 5 7 (rowBag A)) (hb : b ∈ roots k) (three : S.card = 3)
    (eq : rowBag B = punctures 5 (seventhBag S) + cycleBag 5 b) : False := by
  have rows := seventeen_punctured ho least size pair l hb three eq
  have low := punctured_low ho.pos size pair.1 pair.2.1 rows l hb eq
  obtain ⟨z, hz, ne, odd⟩ := odd_pentagons ho.pos l
  have nz := letter_ne_zero (by decide : 7 ≠ 0) hz
  have even := even_punctures (seventh_letters (dvd_refl 7) S)
    (letter_ne_zero ho.pos.ne' hb) nz ne eq
  let f := fun t => powerCount 5 z (rowBag (correctedList A B t))
  have symm (t : G) : f t⁻¹ = f t := by
    by_cases base : t = 1
    · rw [base, inv_one]
    exact (inverse_count ho.pos pair.1 pair.2.1 ne t).trans
      (score_low ho.pos size pair.1 pair.2.1 rows base (low _ base) hz).symm
  have total := even_inverse (by rw [size]; decide) f
    (away_identity ho.pos pair.1 pair.2.1 ne) symm
  simp only [f, away_count ne, sum_add_distrib, links_total ho.pos pair.1 nz,
    links_total ho.pos pair.2.1 nz] at total
  omega

end ConductorDescent.SmallNorm
