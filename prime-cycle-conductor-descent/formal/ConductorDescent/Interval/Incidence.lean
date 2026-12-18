module

public import ConductorDescent.Interval.Slots
public import ConductorDescent.Interval.SingleCuts

/-!
# The single-incidence test for arbitrary slot labels

For each fixed nonzero difference of the two labels, the directed
products cannot come from just one ordered pair of slots. This part
only uses divisibility of the selected counts.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u v w

open Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Group G] [Fintype G] {J : Type v}
  {E : Type w} [AddGroup E]

/-- The directed difference with both marks given label zero. -/
@[expose]
def gap (a : J → E) (i j : Option J) : E := i.elim 0 a - j.elim 0 a

/-- A pair of slots is the only incidence of its nonzero difference,
among all ordered pairs within either row. -/
@[expose]
def Isolated (a b : J → E) (i j : Option J) : Prop :=
  gap a i j ≠ 0 ∧
  (∀ l m, gap a l m = gap a i j → l = i ∧ m = j) ∧
  (∀ l m, gap b l m ≠ gap a i j)

namespace Slots

variable {A B : Slots p J G} {a b : J → E}

/-- Number of terms of one directed difference in one row. -/
@[expose]
noncomputable def terms (A : Slots p J G) (a : J → E) (d : E) (t : G) : ℕ :=
  (univ.filter fun x => gap a (A.slot x) (A.slot (x * t)) = d).card

/-- The two rows together supply a multiple of p at every lag and
every nonzero difference. -/
@[expose]
def Divisible (A B : Slots p J G) (a b : J → E) : Prop :=
  ∀ d, d ≠ 0 → ∀ t, p ∣ A.terms a d t + B.terms b d t

theorem Divisible.swap (h : Divisible A B a b) : Divisible B A b a :=
  fun d hd t => Nat.add_comm _ _ ▸ h d hd t

theorem terms_zero (A : Slots p J G) (a : J → E) {d : E}
    (none : ∀ i j, gap a i j ≠ d) (t : G) : A.terms a d t = 0 := by
  simp [terms, none]

theorem terms_single (A : Slots p J G) (a : J → E) {i j : Option J}
    (single : ∀ l m, gap a l m = gap a i j → l = i ∧ m = j) (t : G) :
    A.terms a (gap a i j) t = cuts (A.sites i) (A.sites j) t := by
  apply congrArg Finset.card
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_sites]
  exact ⟨single _ _, fun h => congrArg₂ (gap a) h.1 h.2⟩

theorem Divisible.no_isolated (h : Divisible A B a b)
    (lo : 2 ≤ p) (cop : p.Coprime (Fintype.card G)) (i j : Option J) :
    ¬ Isolated a b i j := by
  rintro ⟨nz, one, none⟩
  have x := A.card_sites (by omega) i
  have y := A.card_sites (by omega) j
  apply single_cuts (S := A.sites i) (T := A.sites j) lo cop (by split_ifs at x <;> omega)
    (by split_ifs at y <;> omega) (card_pos.mp (by split_ifs at x <;> omega))
    (card_pos.mp (by split_ifs at y <;> omega))
  intro t
  simpa only [terms_single A a one, terms_zero B b none, Nat.add_zero] using h _ nz t

end Slots

end ConductorDescent.Interval
