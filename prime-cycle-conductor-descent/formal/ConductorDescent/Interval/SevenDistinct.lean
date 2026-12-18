module

public import ConductorDescent.Interval.SevenOmission
import ConductorDescent.Interval.ShortLengths

/-!
# The limiting comparison of two and four letters

A vanishing list of eight fifteenth roots consists of a triangle
and a pentagon. Multiplicities in one cube class differ by at most
one. Thus two equal letters cannot be replaced by four letters off
their cube class.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

variable {X Y : Multiset ℂ} {a : ℂ}

private theorem spread (cyc : Cycles 15 X) (size : X.card = 8)
    {x y : ℂ} (same : x ^ 3 = y ^ 3) : X.count x ≤ X.count y + 1 := by
  have odd : Odd 15 := by decide
  obtain ⟨r, s, rp, sp, rd, sd, len, b, hb, c, hc, eq⟩ := two_of_even odd
    (least_three odd (by decide)) cyc (by omega) ⟨4, by omega⟩ (by omega)
  have lr := odd_ge_three rp (odd.of_dvd_nat rd)
  have ls := odd_ge_three sp (odd.of_dvd_nat sd)
  obtain ⟨i, hi⟩ := odd.of_dvd_nat rd
  obtain ⟨j, hj⟩ := odd.of_dvd_nat sd
  have nb := letter_ne_zero (by decide : 15 ≠ 0) hb
  have nc := letter_ne_zero (by decide : 15 ≠ 0) hc
  rw [eq, Multiset.count_add, Multiset.count_add]
  rcases (show r = 3 ∨ s = 3 by omega) with rfl | rfl
  · rw [balanced_triangle nb _ _ same, cycle_multiplicity sp nc]
    split <;> omega
  · rw [balanced_triangle nc _ _ same, cycle_multiplicity rp nb]
    split <;> omega

private theorem no_double (left : AllLetters 15 X) (right : AllLetters 15 Y)
    (eq : X.sum = Y.sum) (size : X.card = 2) (four : Y.card = 4)
    (none : ∀ z ∈ X, z ∉ Y) : X.Nodup := by
  obtain ⟨Z, len, bal, _, cyc⟩ := exchange left right eq
  obtain ⟨u, v, rfl⟩ := Multiset.card_eq_two.mp size
  by_cases e : u = v
  swap
  · simp [e]
  subst v
  have hu := left u (by simp)
  have nz := letter_ne_zero (by decide : 15 ≠ 0) hu
  have w := root_primitive 3 (by decide)
  have nu : u * root 3 ≠ u := fun h =>
    w.ne_one (by decide) (mul_left_cancel₀ nz (h.trans (mul_one _).symm))
  have same : (u * root 3) ^ 3 = u ^ 3 := by rw [mul_pow, w.pow_eq_one, mul_one]
  have l := bal _ _ same
  have r := spread cyc (by rw [Multiset.card_add]; omega) same
  rw [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero.mpr (none u (by simp))] at r
  simp [nu] at l
  omega

theorem distinct_at_four (left : AllLetters 15 X) (right : AllLetters 15 Y)
    (eq : X.sum = Y.sum) (size : X.card = 2) (four : Y.card = 4)
    (single : powerImage 3 X = {a}) (outside : 4 ≤ ((powerImage 3 Y).erase a).card) :
    X.Nodup ∧ Y.Nodup := by
  have reach := outside.trans (card_le_card (erase_subset a (powerImage 3 Y)))
  have stop := cubes_le Y
  have miss : a ∉ powerImage 3 Y := by
    intro hit
    rw [card_erase_of_mem hit] at outside
    omega
  constructor
  · apply no_double left right eq size four
    intro z hz hy
    have h : z ^ 3 ∈ powerImage 3 X :=
      Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hz)
    rw [single, mem_singleton] at h
    exact miss (h ▸ Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hy))
  · apply Multiset.Nodup.of_map (fun z => z ^ 3)
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    rw [Multiset.card_map]
    change (powerImage 3 Y).card = _
    omega

end ConductorDescent.Interval.Triangles
