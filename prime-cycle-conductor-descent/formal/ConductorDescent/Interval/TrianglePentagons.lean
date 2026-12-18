module

public import ConductorDescent.Interval.PowerImages
public import ConductorDescent.Interval.TriangleSupport
import ConductorDescent.Interval.TriangleChain

/-!
# A pentagon meeting a correction

The five cubes of a pentagon through one exhaust the fifth roots.
A second pentagon outside the fifteenth roots and its inverse would
give ten further cubes, exceeding the support bound. A thirteen-cycle
and a pentagon through one would also need too many cubes.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary

variable {k p : ℕ} {X : Multiset ℂ} {a b : ℂ} {S : Finset ℂ}

theorem images (hk : k ≠ 0) (ha : a ∈ roots k) (pp : p.Prime) (ne : p ≠ 3)
    (sub : cycleBag p a ≤ X) (all : ∀ z ∈ X, z ^ 3 ∈ S) :
    ∃ A : Finset ℂ, A ⊆ S ∧ A.card = p ∧ ∀ z ∈ A, z ^ p = (a ^ p) ^ 3 :=
  cycle_image (by decide : Nat.Prime 3) hk ha pp ne sub all

/-- Under the inverse-closed cube support bound for an odd alphabet,
a pentagon through one forces every pentagon into the fifteenth roots. -/
theorem Support.fifths_in_base (supp : Support X) (ko : Odd k)
    (ha : a ∈ roots k) (hb : b ∈ roots k)
    (a5 : a ^ 5 = 1) (sa : cycleBag 5 a ≤ X) (sb : cycleBag 5 b ≤ X) : (b ^ 5) ^ 3 = 1 := by
  obtain ⟨S, small, inv, all⟩ := supp
  obtain ⟨A, ain, ca, pa⟩ := images ko.pos.ne' ha (by decide) (by decide) sa all
  obtain ⟨B, bs, cb, pb⟩ := images ko.pos.ne' hb (by decide) (by decide) sb all
  rw [a5, one_pow] at pa
  let C := B.image (·⁻¹)
  have cs : C ⊆ S := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact inv _ (bs hw)
  have cc : C.card = 5 := (Finset.card_image_of_injective _ inv_injective).trans cb
  let x := (b ^ 5) ^ 3
  have pc (z : ℂ) (hz : z ∈ C) : z ^ 5 = x⁻¹ := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [inv_pow, pb _ hw]
  by_contra ne
  have xn : x ≠ x⁻¹ := by
    intro eq
    have hx : x ∈ roots k := letter_pow (letter_pow hb)
    apply no_square ko hx ne
    exact (pow_two x).trans ((congrArg (x * ·) eq).trans
      (mul_inv_cancel₀ (letter_ne_zero ko.pos.ne' hx)))
  have ab : Disjoint A B := Finset.disjoint_left.mpr fun z l r =>
    ne ((pb z r).symm.trans (pa z l))
  have ac : Disjoint A C := Finset.disjoint_left.mpr fun z l r =>
    ne (inv_eq_one.mp ((pc z r).symm.trans (pa z l)))
  have bc : Disjoint B C := Finset.disjoint_left.mpr fun z l r =>
    xn ((pb z l).symm.trans (pc z r))
  have le := (Finset.card_le_card (Finset.union_subset (Finset.union_subset ain bs) cs)).trans small
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ac, bc⟩),
    Finset.card_union_of_disjoint ab, ca, cb, cc] at le
  omega

/-- A thirteen-cycle cannot share the support with a pentagon when
both cycles contain one. -/
theorem Support.no_thirteen (supp : Support X) (hk : k ≠ 0)
    (ha : a ∈ roots k) (hb : b ∈ roots k) (a13 : a ^ 13 = 1) (b5 : b ^ 5 = 1)
    (sa : cycleBag 13 a ≤ X) (sb : cycleBag 5 b ≤ X) : False := by
  obtain ⟨S, small, _, all⟩ := supp
  obtain ⟨A, ain, ca, pa⟩ := images hk ha (by decide) (by decide) sa all
  obtain ⟨B, bs, cb, pb⟩ := images hk hb (by decide) (by decide) sb all
  rw [a13, one_pow] at pa
  rw [b5, one_pow] at pb
  have is_one (z : ℂ) (h : z ∈ A ∩ B) : z = 1 :=
    coprime_roots (by decide : Nat.Coprime 13 5) (pa z (Finset.mem_inter.mp h).1)
      (pb z (Finset.mem_inter.mp h).2)
  have overlap : (A ∩ B).card ≤ 1 :=
    Finset.card_le_one.mpr fun u hu v hv => (is_one u hu).trans (is_one v hv).symm
  have le := (Finset.card_le_card (Finset.union_subset ain bs)).trans small
  have total := Finset.card_union_add_card_inter A B
  omega

end ConductorDescent.Interval.Triangles
