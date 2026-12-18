module

import ConductorDescent.SmallNorm.PentadBounds
public import ConductorDescent.SmallNorm.CycleLengths
import ConductorDescent.Interval.Realization
import ConductorDescent.SmallNorm.FiveSevenTests
import ConductorDescent.SmallNorm.EvenTwelve
import ConductorDescent.SmallNorm.EightArrays
import ConductorDescent.SmallNorm.Generators
import ConductorDescent.Interval.PowerImages

/-!
# A row of sum one at order ten contains one

Completing by the two nonidentity third roots gives a list of
length twelve. A decomposition into triangles contains the unit.
The remaining case, two punctured cycles of lengths five and seven,
violates one of the character bounds on the subgroup of order five.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary

universe u

variable {G : Type u} [Group G] [Fintype G] {k : ℕ} {A B : G → ℂ}
  {w ξ : ℂ}

namespace FiveSeven

private theorem completed (h : IsPrimitiveRoot ξ 105) :
    cycleBag 5 (ξ ^ 35) + cycleBag 7 (ξ ^ 70) =
      ξ ^ 35 ::ₘ ξ ^ 70 ::ₘ rowBag (fun i => ξ ^ word i) := by
  have add (i j : ℕ) : ξ ^ i * ξ ^ j = ξ ^ ((i + j) % 105) := by rw [mod_power h, pow_add]
  rw [Eight.array_five h, Eight.array_seven h, Eight.row_array]
  simp only [add, Nat.reduceAdd, Nat.reduceMod, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, Multiset.singleton_add, Multiset.cons_add]
  rw [Multiset.cons_swap (ξ ^ 14) (ξ ^ 70), Multiset.cons_swap (ξ ^ 98) (ξ ^ 70),
    Multiset.cons_swap (ξ ^ 77) (ξ ^ 70), Multiset.cons_swap (ξ ^ 56) (ξ ^ 70)]
  rfl

theorem exclude (hk : 0 < k) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) (hw : IsPrimitiveRoot w 3)
    (form : w ::ₘ w ^ 2 ::ₘ rowBag A = cycleBag 5 w + cycleBag 7 (w ^ 2)) : False := by
  obtain ⟨ξ, root, eq, _, _⟩ := generator hw (root_primitive 5 (by decide))
    (root_primitive 7 (by decide))
  have sq : ξ ^ 70 = w ^ 2 := by rw [← eq, ← pow_mul]
  have h := completed root
  rw [eq, sq, ← form, Multiset.cons_inj_right, Multiset.cons_inj_right] at h
  obtain ⟨t, read⟩ := Interval.match_bags h.symm
  obtain ⟨s, sides⟩ := partition size
  obtain ⟨r, aligned⟩ := align sides.halves t
  obtain ⟨g, p, q, low, bp, bq, layout⟩ := number_pentads sides aligned
  obtain ⟨a, b, fail⟩ := violation r p q low bp bq
  exact layout.test (U := word ∘ slot r true ∘ order p) (V := word ∘ slot r false ∘ order q)
    hk size pair root (by intro i; simp only [Function.comp_apply, read])
    (by intro i; simp only [Function.comp_apply, read]) a b fail

private theorem separate {q : ℕ} {a : ℂ} (hw : IsPrimitiveRoot w 3)
    (qp : q.Prime) (ne : q ≠ 3) (hit : w ∈ cycleBag q a) (other : w ^ 2 ∈ cycleBag q a) :
    False := by
  have eq : w = w ^ 2 := Interval.equal_powers ((Nat.coprime_primes qp (by decide)).mpr ne)
    qp.pos ((cycle_power qp hit).trans (cycle_power qp other).symm)
    (by rw [pow_right_comm w 2, hw.pow_eq_one, one_pow])
  exact (by decide : (1 : ℕ) ≠ 2) (hw.pow_inj (by decide) (by decide) (by rwa [pow_one]))

theorem no_split (hk : 0 < k) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) (hw : IsPrimitiveRoot w 3)
    (split : Two k 5 7 (w ::ₘ w ^ 2 ::ₘ rowBag A)) : False := by
  obtain ⟨_, _, a, ha, b, hb, eq⟩ := split
  have hit : w ∈ cycleBag 5 a + cycleBag 7 b := by rw [← eq]; simp
  have other : w ^ 2 ∈ cycleBag 5 a + cycleBag 7 b := by rw [← eq]; simp
  have nz := hw.ne_zero (by decide)
  have change {x c : ℂ} {q : ℕ} (qp : q.Prime) (hx : x ≠ 0) (hc : c ∈ roots k)
      (mem : x ∈ cycleBag q c) : cycleBag q c = cycleBag q x :=
    Eight.cycle_by_power qp (letter_ne_zero hk.ne' hc) hx (cycle_power qp mem).symm
  rcases Multiset.mem_add.mp hit with h | h
  · have y := (Multiset.mem_add.mp other).resolve_left (separate hw (by decide) (by decide) h)
    rw [change (by decide) nz ha h, change (by decide) (pow_ne_zero _ nz) hb y] at eq
    exact exclude hk size pair hw eq
  have y := (Multiset.mem_add.mp other).resolve_right (separate hw (by decide) (by decide) h)
  rw [change (by decide) (pow_ne_zero _ nz) ha y, change (by decide) nz hb h] at eq
  apply exclude hk size pair (hw.pow_of_coprime 2 (by decide))
  rw [← pow_mul, ← mod_power hw (2 * 2), show (2 * 2) % 3 = 1 by decide, pow_one,
    Multiset.cons_swap, eq]

end FiveSeven

theorem positive_has_one (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) (sum : rowSum A = 1) : 1 ∈ rowBag A := by
  let w := root 3
  have hw : IsPrimitiveRoot w 3 := root_primitive _ (by decide)
  have w1 := hw.ne_one (by decide)
  have w2 : w ^ 2 ≠ 1 := fun e => (by decide : ¬ 3 ∣ 2) (hw.dvd_of_pow_eq_one _ e)
  let T := w ::ₘ w ^ 2 ::ₘ rowBag A
  have letters : AllLetters k T := by
    have known : IsLetter k w := letter_of_dvd (least.symm ▸ Nat.minFac_dvd k) hw.pow_eq_one
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact known
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact letter_pow known
    exact letters_rowBag _ pair.1 x hx
  have len : T.card = 12 := by simp [T, size]
  have zero : T.sum = 0 := by
    have h := hw.geom_sum_eq_zero (by decide)
    rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_three] at h
    norm_num at h
    unfold T
    rw [Multiset.sum_cons, Multiset.sum_cons,
      show (rowBag A).sum = 1 from sum]
    linear_combination h
  rcases twelve_at_three ho least (short_zero_cycles ho least T letters len.le zero) len with
    balanced | split
  · have hit : 1 ∈ T := Multiset.count_pos.mp (by
      rw [balanced 1 w (by rw [one_pow, hw.pow_eq_one])]
      exact Multiset.count_pos.mpr (Multiset.mem_cons_self _ _))
    simpa [T, Ne.symm w1, Ne.symm w2] using hit
  exact (FiveSeven.no_split ho.pos size pair hw split).elim

end ConductorDescent.SmallNorm.Time.Ten
