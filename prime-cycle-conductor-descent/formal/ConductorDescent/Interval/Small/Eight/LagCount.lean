module

public import ConductorDescent.Interval.Small.Eight.Isolate
import ConductorDescent.SmallNorm.Labels
import ConductorDescent.Interval.Test
import ConductorDescent.Interval.PrimeInventory

/-!
# A forbidden multiplicity at a single lag
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


/-- Number of sites with 105th-power ratio d at right lag t. -/
@[expose]
noncomputable def hits (A : G → ℂ) (t : G) (d : ℂ) : ℕ :=
  ∑ x, if A x ^ 105 / A (x*t) ^ 105 = d then 1 else 0

theorem corrected_hits (hk : k ≠ 0) (ha : IsRow k A) (hb : IsRow k B)
    {d : ℂ} (nd : d ≠ 1) :
    powerCount 105 d (rowBag (correctedList A B t)) = hits A t d + hits B t d := by
  rw [powerCount_row,Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_option]
  simp only [correctedList,completedRow,Sum.elim_inl,Sum.elim_inr,Option.elim_none,
    Option.elim_some,one_pow,ite_eq_right nd.symm,zero_add,hits,star_eq_inv hk (ha _),
    star_eq_inv hk (hb _),← div_eq_mul_inv,div_pow]

theorem restriction (ho : Odd k) (least : 3 = k.minFac)
    (size : Fintype.card G = 8) (pair : (A,B) ∈ legendrePairs k G)
    (sb : rowSum B = -1 ∨ rowSum B = 1)
    (pos : rowSum A = 1) (nt : t ≠ 1) (ha : a ∈ roots k) (ne : a ^ 105 ≠ 1) :
    let n := hits A t (a ^ 105) + hits B t (a ^ 105)
    n = 0 ∨ n = 3 ∨ 5 ≤ n := by
  have cof := lag_labels ho.pos pair.1 pair.2.1 (positive_labels ho least size pair.1 pos)
    (few ho least size pair.2.1 sb) t
  have row := Interval.corrected_row (P := (A,B)) pair.1 pair.2.1 t
  have low := allowed ho least (letters_rowBag _ row) (Interval.corrected_zero pair nt)
    (cof.trans (by decide)) ha
  rw [corrected_hits ho.pos.ne' pair.1 pair.2.1 ne] at low
  exact low

end ConductorDescent.Interval.Small.EightSites
