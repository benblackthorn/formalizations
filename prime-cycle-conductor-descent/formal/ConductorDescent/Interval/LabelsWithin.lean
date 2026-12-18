module

public import ConductorDescent.Interval.LabelsBin

/-!
# Counting products inside a slot

If both sets of four labels are distinct, the only corrected entries
equal to one are the corrections themselves. Their power class has
exactly twice the prime length.
-/

public section

namespace ConductorDescent.Interval.Labels

universe u v

open Boundary Finset
open scoped Classical

variable {k p j : ℕ} {G : Type u} {W V : G → ℂ} {J : Type v}
  (A : Marked k p J W) (B : Marked k p J V)

/-- Distinctness includes the zero label on the mark. -/
@[expose]
def Distinct : Prop := Function.Injective (fun i : Option J => i.elim 0 A.code)

theorem same_slot (h : Distinct A) (x y : G) :
    W x ^ p = W y ^ p ↔ A.slots.slot x = A.slots.slot y := by
  rw [← A.at_site, ← A.at_site]
  exact (value_injective.comp h).eq_iff

theorem injective (h : Distinct A) : Function.Injective W := by
  intro x y e
  have eq := (same_slot A h x y).mp (congrArg (· ^ p) e)
  rw [A.rotated x, A.rotated y, eq] at e
  have same := mul_right_cancel₀ (letter_ne_zero A.hk (A.letters _)) e
  exact Option.some.inj (A.slots.coord.injective (Prod.ext eq (Subtype.ext same)))

variable [Group G]

omit [Group G] in
private theorem power_iff (h : Distinct A) (l : IsRow k W) (x y : G) :
    (W x * star (W y)) ^ p = 1 ↔ A.slots.slot x = A.slots.slot y := by
  rw [star_eq_inv A.hk (l y), ← div_eq_mul_inv, div_pow,
    div_eq_one_iff_eq (pow_ne_zero _ (letter_ne_zero A.hk (l y))), same_slot A h]

private theorem not_one (h : Distinct A) (l : IsRow k W) (x t : G) (ne : t ≠ 1) :
    W x * star (W (x * t)) ≠ 1 := by
  rw [star_eq_inv A.hk (l _), ← div_eq_mul_inv, Ne,
    div_eq_one_iff_eq (letter_ne_zero A.hk (l _))]
  exact fun e => ne (mul_left_cancel ((injective A h e).symm.trans (mul_one x).symm))

variable [Fintype G] [Fintype J]

/-- Count the lag products whose endpoints are in the same slot. -/
@[expose]
noncomputable def within (S : Slots p J G) (t : G) : ℕ :=
  ∑ i, cuts (S.sites i) (S.sites i) t

private theorem by_slot (S : Slots p J G) (t : G) :
    within S t = ∑ x, if S.slot x = S.slot (x * t) then 1 else 0 := by
  simp only [within, cuts, card_filter]
  simp only [Slots.sites, sum_filter, mem_filter, mem_univ, true_and, ← ite_and]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases e : S.slot x = S.slot (x * t)
  · simp [e]
  simp [e, show ∀ i, ¬ (S.slot x = i ∧ S.slot (x * t) = i) from
    fun _ ⟨u, v⟩ => e (u.trans v.symm)]

theorem within_total (hp : 0 < p) (x : Distinct A) (y : Distinct B)
    (l : IsRow k W) (r : IsRow k V) {t : G} (ne : t ≠ 1)
    (cyc : SplitsIntoCycles j p (correctedList W V t)) :
    within A.slots t + within B.slots t + 2 = 2 * p := by
  have eq := full_bin hp cyc 1
  rw [card_filter, card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_option, Fintype.sum_option, Fintype.sum_option, Fintype.sum_option] at eq
  simp only [one_pow, correctedList, completedRow, Sum.elim_inl, Sum.elim_inr,
    Option.elim_none, Option.elim_some, power_iff A x l, power_iff B y r,
    not_one A x l _ t ne, not_one B y r _ t ne, ↓reduceIte, sum_const_zero, add_zero] at eq
  rw [by_slot, by_slot]
  omega

end ConductorDescent.Interval.Labels
