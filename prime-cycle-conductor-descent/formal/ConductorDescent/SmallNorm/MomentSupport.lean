module

public import ConductorDescent.SmallNorm.PentagonTest
public import ConductorDescent.SmallNorm.SparsePeriods
public import ConductorDescent.SmallNorm.Labels

/-!
# The support of a two-direction test

An entry contributing to a moment against seventh roots has
prescribed thirty-fifth power. If the row has only four such
powers, differences in the fifth and seventh directions keep
the support small enough to remove all the remaining periods.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {G : Type u} [CommGroup G] {f : ℂ → G} {d e x w : ℂ}

theorem shift_seven (hd : d ∈ roots 7) (w e : ℂ) : d / w * (e / d) = e / w := by
  have nd := letter_ne_zero (by decide : 7 ≠ 0) hd
  rw [div_mul_div_comm, mul_comm w d, mul_div_mul_left _ _ nd]

private theorem support_diff {T : Finset ℂ}
    (van : ∀ z : ℂ, z ≠ 0 → z ^ 35 ∉ T → f z = 1) (hx : x ∈ roots 35) :
    ∀ z : ℂ, z ≠ 0 → z ^ 35 ∉ T → difference x f z = 1 := by
  intro z nz out
  have miss : (z * x) ^ 35 ∉ T := by
    rwa [mul_pow, show x ^ 35 = 1 from hx, mul_one]
  rw [difference_apply, van z nz out,
    van _ (mul_ne_zero nz (letter_ne_zero (by decide : 35 ≠ 0) hx)) miss, div_one]

variable [Fintype G] {B : G → ℂ} {D : Multiset ℂ}

theorem targets_off {z : ℂ} (nz : z ≠ 0) (legal : AllLetters 35 D)
    (miss : ∀ i, B i ^ 35 ≠ (z ^ 35)⁻¹) : targets B D z = 1 := by
  apply prod_eq_one
  intro i _
  have out : z * B i ∉ D := fun hit => miss i (target_label legal nz _ hit)
  rw [Multiset.count_eq_zero.mpr out, pow_zero]

theorem sparse_rectangle {P : ℕ → Prop} {b : ℕ} (h : moment B D ∈ periodGroup G P)
    (large : ∀ i, P i → i ≠ 5 → i ≠ 7 → i.Prime ∧ 11 ≤ i ∧ i ≤ b)
    (legal : AllLetters 35 D) (few : (powerImage 35 (rowBag B)).card ≤ 4) :
    RectangleLaw (moment B D) := by
  let U := powerImage 35 (rowBag B)
  let T := U ∪ U.image Inv.inv
  have small : T.card < 11 :=
    (card_union_le _ _).trans_lt ((Nat.add_le_add few (card_image_le.trans few)).trans_lt
      (by decide))
  have van (z : ℂ) (nz : z ≠ 0) (out : z ^ 35 ∉ T) : moment B D z = 1 := by
    have mem (i) : B i ^ 35 ∈ U := Multiset.mem_toFinset.mpr
      (Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ (mem_univ_val i)))
    rw [moment, targets_off nz legal, targets_off (inv_ne_zero nz) legal, div_one]
    · intro i e
      rw [inv_pow, inv_inv] at e
      exact out (mem_union_left _ (e ▸ mem i))
    intro i e
    exact out (mem_union_right _ (mem_image.mpr ⟨_, mem i, by rw [e, inv_inv]⟩))
  intro v hv d hd e he w nw
  have down := difference_mem h hv (Q := fun i => P i ∧ i ≠ 5)
    fun _ good ne => ⟨good, ne⟩
  have shift := seventh_quotient he hd
  have next := difference_mem down shift (Q := fun i => P i ∧ i ≠ 5 ∧ i ≠ 7)
    fun _ good ne => ⟨good.1, good.2, ne⟩
  have nd := letter_ne_zero (by decide : 7 ≠ 0) hd
  have eq := sparse_periods next
    (fun i ok => large i ok.1 ok.2.1 ok.2.2) small
    (support_diff (support_diff van (letter_of_dvd (by decide) hv))
      (letter_of_dvd (by decide) shift)) (div_ne_zero nd nw)
  rw [difference_apply, shift_seven hd] at eq
  exact div_eq_one.mp eq

end ConductorDescent.SmallNorm
