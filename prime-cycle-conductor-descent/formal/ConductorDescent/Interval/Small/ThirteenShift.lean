module

public import ConductorDescent.Interval.Small.ShortFives
import ConductorDescent.SmallNorm.Projection
import ConductorDescent.Further.Range.IntegralGap

/-!
# Four seven-cycles at each nonidentity lag under the two row covers at order thirteen
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable [Group G]

theorem seven_only (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 13)
    (pair : (A, B) ∈ legendrePairs k G)
    (left : Cover 35 2 1 (rowBag A)) (right : Cover 35 2 1 (rowBag B)) (t : G) (ne : t ≠ 1) :
    Uniform k 7 (rowBag (correctedList A B t)) := by
  obtain ⟨S, T, eq, l, r⟩ := lag35 ko least (by omega) pair left right t ne
  obtain ⟨i, si, _⟩ := multipliers l
  obtain ⟨j, sj, _⟩ := multipliers r
  have size := corrected_length A B t
  rw [eq, Multiset.card_add] at size
  have empty : S = 0 := Multiset.card_eq_zero.mp (by omega)
  rwa [eq, empty, zero_add]

theorem no_positive_thirteen (ko : Odd k) (least : 5 = k.minFac)
    (n : Fintype.card G = 13) (pair : (A, B) ∈ legendrePairs k G)
    (left : Double k 5 7 A) (right : Cover 35 2 1 (rowBag B)) : False := by
  have lags := seven_only ko least n pair (left.cover (by decide) (by decide)) right
  have total := powered_identity ko.pos pair.1 pair.2.1 (by decide : Nat.Coprime 5 7) lags
  obtain ⟨a, ha, b, hb, eq⟩ := left.plus (by omega)
  have dv : 7 ∣ k := by obtain ⟨X, _, h⟩ := left.form; exact h.2.1
  have sum : rowSum (fun i => A i ^ 5) = 1 + (5 : ℂ) * a ^ 5 := by
    rw [← row_power, eq]
    simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add,
      Multiset.sum_singleton, one_pow, collapse left.left,
      off_block left.right dv hb (by decide : Nat.Coprime 5 7), add_zero, Nat.cast_ofNat]
  have mem {U : G → ℂ} (row : IsRow k U) :
      rowSum (fun x => U x ^ 5) ∈ AddSubgroup.closure (roots k) :=
    AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.subset_closure (letter_pow (row i)))
  exact integral_gap ko.pos (by decide : 3 ≤ (5 : ℕ)) (mem pair.2.1) (mem pair.1)
    (AddSubgroup.subset_closure (letter_pow (j := 5) ha))
    (pow_ne_zero 5 (letter_ne_zero ko.pos.ne' ha)) (by simpa using sum)
    ((add_comm _ _).trans total)

end ConductorDescent.Interval.Small
