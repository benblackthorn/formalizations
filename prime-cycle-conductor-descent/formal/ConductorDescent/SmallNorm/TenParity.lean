module

import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.SmallNorm.TenTests

/-!
# The parity equation at order ten

In characteristic two crossing a cut is the sum of its two endpoint
indicators. A vanishing row drops out. For a completed row only its
added marks remain, paired with each selected occurrence.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary Finset

universe u

variable {G : Type u} [Fintype G] {A B : G → ℂ} {k : ℕ}
  {s : G → Bool} {W : ℂ → ZMod 2} {a : ℂ} {X : Multiset ℂ}

private theorem twice (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- Pair a site with the marked entries in both orientations. -/
@[expose]
noncomputable def contribution (W : ℂ → ZMod 2) (X : Multiset ℂ) (x : ℂ) : ZMod 2 :=
  (X.map (fun y => W (x * star y) + W (y * star x))).sum

private theorem annihilate (ho : Odd k) (test : CosetWeight W) (ha : a ∈ roots k)
    (l : AllLetters k X) (zero : X.sum = 0) (few : (powerImage 105 X).card ≤ 9)
    {x : ℂ} (hx : x ∈ roots k) : contribution (translate W a) X x = 0 := by
  have left := test.transform ho few (fun z => x * star z * star a)
    (fun z => x ^ 105 * star z * star a ^ 105)
    (fun z hz => letter_product_star (letter_product_star hx (l z hz)) ha)
    (by rw [Multiset.sum_map_mul_right, Multiset.sum_map_mul_left,
      sum_map_star, zero, star_zero, mul_zero, zero_mul])
    (fun z => by rw [mul_pow, mul_pow, star_pow])
  have right := test.transform ho few (fun z => z * star x * star a)
    (fun z => z * star x ^ 105 * star a ^ 105)
    (fun z hz => letter_product_star (letter_product_star (l z hz) hx) ha)
    (by rw [Multiset.sum_map_mul_right, Multiset.sum_map_mul_right, Multiset.map_id',
      zero, zero_mul, zero_mul])
    (fun z => by rw [mul_pow, mul_pow])
  simp only [contribution, translate, Multiset.sum_map_add, left, right, zero_add]

private theorem crossing_parity (b : Bool) :
    crossing W A s = ∑ x, if s x = b then contribution W (rowBag A) (A x) else 0 := by
  let F := fun x y => W (A x * star (A y))
  have point (x y : G) : (if s x = s y then 0 else F x y) =
      (if s x = b then F x y else 0) + (if s y = b then F x y else 0) := by
    cases s x <;> cases s y <;> cases b <;> simp [twice]
  have eq (x) : contribution W (rowBag A) (A x) = ∑ y, F x y + ∑ y, F y x := by
    rw [contribution, rowBag, Multiset.map_map]
    exact sum_add_distrib
  change (∑ x, ∑ y, if s x = s y then 0 else F x y) = _
  simp only [point, sum_add_distrib, eq, ← ite_sum_zero]
  rw [sum_comm (f := fun x y => if s y = b then F x y else 0)]
  simp only [← ite_sum_zero]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by split <;> rfl

variable [Group G]

theorem Data.parity (h : Data k A B s) (test : CosetWeight W) (ha : a ∈ roots k)
    (legal : AllLetters k X) (sum : rowSum B + X.sum = 0) (base : AllLetters 105 X)
    (b : Bool) : (∑ x, if s x = b then contribution (translate W a) X (B x) else 0) = 0 := by
  have left : crossing (translate W a) A s = 0 := by
    rw [crossing_parity b]
    apply sum_eq_zero
    intro x _
    split
    · exact annihilate h.odd test ha (letters_rowBag _ h.pair.1) h.zero (h.left.trans (by decide))
        (h.pair.1 x)
    rfl
  have hit := h.translated test ha
  rw [left, zero_add, twice, smul_zero, add_zero, crossing_parity b] at hit
  have one : (powerImage 105 X).card ≤ 1 := by
    apply card_le_one.mpr
    intro z hz w hw
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hw)
    exact (base _ hu).trans (base _ hv).symm
  have few := (labels_add 105 (rowBag B) X).trans
    ((Nat.add_le_add h.right one).trans (by decide : 3 + 1 ≤ 9))
  refine Eq.trans (sum_congr rfl fun x _ => ?_) hit
  have both := annihilate h.odd test ha (X := rowBag B + X)
    (fun z hz => (Multiset.mem_add.mp hz).elim (letters_rowBag _ h.pair.2.1 z) (legal z))
    (by rw [Multiset.sum_add]; exact sum) few (h.pair.2.1 x)
  rw [contribution, Multiset.map_add, Multiset.sum_add] at both
  split
  · exact add_left_cancel (both.trans (twice _).symm)
  rfl

end ConductorDescent.SmallNorm.Time.Ten
