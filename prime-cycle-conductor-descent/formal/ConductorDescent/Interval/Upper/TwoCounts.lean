module

public import ConductorDescent.Interval.Upper.AxisCounts
import ConductorDescent.Interval.LagProduct
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# The two possible corrected agreement counts at nonidentity lags in order thirty-four
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

open SmallNorm

private theorem two_thirteen (cyc : Uniform k 13 X) (size : X.card = 26)
    (total : X.prod = 1) : powerCount 13 1 X = 0 ∨ powerCount 13 1 X = 26 := by
  obtain ⟨i, len, c, _, eq⟩ := multipliers cyc
  have n : i = 2 := by omega
  subst i
  rw [Fin.sum_univ_two] at eq
  have p : Nat.Prime 13 := by decide
  have div : 13 ∣ ∑ i : Fin 13, i.val := by decide
  rw [eq, Multiset.prod_add, phase_product _ p.ne_zero _ div,
    phase_product _ p.ne_zero _ div] at total
  rw [eq, powerCount_add, count_full p (dvd_refl _), count_full p (dvd_refl _)]
  by_cases yes : c 0 ^ 13 = 1
  · rw [yes, one_mul] at total
    rw [ite_eq_left yes, ite_eq_left total]
    exact .inr rfl
  have ne : c 1 ^ 13 ≠ 1 := by
    intro e
    rw [e, mul_one] at total
    exact yes total
  rw [ite_eq_right ne, ite_eq_right yes]
  exact .inl rfl

variable [Group G]

theorem two_counts (hk : 0 < k) (a : IsRow 143 A) (c : IsRow 143 B) (h : Counts k 2 A B)
    (t : G) (ne : t ≠ 1) :
    powerCount 13 1 (rowBag (correctedList A B t)) = 4 ∨
    powerCount 13 1 (rowBag (correctedList A B t)) = 30 := by
  obtain ⟨S, T, eq, l, r, ls, lt⟩ := h t ne
  have labels := lag_letters a c t
  rw [eq] at labels ⊢
  have left : AllLetters 143 S := fun _ x => labels _ (Multiset.mem_add.mpr (.inl x))
  have right : AllLetters 143 T := fun _ x => labels _ (Multiset.mem_add.mpr (.inr x))
  have few := axis_labels hk (by decide : Nat.Coprime 13 11) rfl l left ls
    (one_pow 11) (by decide)
  have sp : S.prod ^ 13 = 1 := product_axis hk rfl (by decide) l left
  have tp : T.prod ^ 11 = 1 := product_axis hk rfl (by decide) r right
  have all := corrected_product (by decide : (143 : ℕ) ≠ 0) a c t
  rw [eq, Multiset.prod_add] at all
  have th : T.prod ^ 13 = 1 := by
    have power := congrArg (· ^ 13) all
    rwa [mul_pow, sp, one_mul, one_pow] at power
  have one := coprime_roots (by decide : Nat.Coprime 11 13) tp th
  have last := two_thirteen r lt one
  rw [powerCount_add, few]
  omega

end ConductorDescent.Interval.Upper
