module

public import ConductorDescent.Boundary.Roots
import ConductorDescent.Interval.PrimeComparison

/-!
# The three exponents at seven

A seventh-root triple of squared modulus two has the same sum of nine
quotients as two copies of one. Each nonidentity quotient therefore occurs
once. No three exponents can form an arithmetic progression, which leaves
just the translates and dilates of `{0,1,3}`.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

/-- A three-set with each nonzero directed difference exactly once. -/
@[expose]
def DifferenceTriple (S : Finset (Fin 7)) : Prop :=
  S.card = 3 ∧ ∀ d : Fin 7, d ≠ 0 → (S.filter fun i => i + d ∈ S).card = 1

variable {S : Finset (Fin 7)}

private theorem shift (i j d : Fin 7) :
    root 7 ^ j.val * star (root 7 ^ i.val) = root 7 ^ d.val ↔ j = i + d := by
  have hr := root_primitive 7 (by decide)
  rw [star_eq_inv (by decide : 7 ≠ 0) (letter_pow hr.pow_eq_one), ← div_eq_mul_inv,
    div_eq_iff (pow_ne_zero _ (hr.ne_zero (by decide))), mul_comm (root 7 ^ d.val),
    ← pow_add, ← pow_mod_orderOf (root 7) (i.val + d.val), ← hr.eq_orderOf, ← Fin.val_add]
  exact ⟨fun h => Fin.ext (hr.pow_inj j.isLt (i + d).isLt h), fun h => by rw [h]⟩

/-- The squared modulus fixes all six directed differences of the triple. -/
theorem seventh_differences (size : S.card = 3)
    (two : (∑ i ∈ S, root 7 ^ i.val) * star (∑ i ∈ S, root 7 ^ i.val) = 2) :
    DifferenceTriple S := by
  have hr := root_primitive 7 (by decide)
  let R := fun i : Fin 7 => root 7 ^ i.val
  let A := fun ij : ↥S × ↥S => R ij.2 * star (R ij.1)
  let B := fun _ : Fin 2 => (1 : ℂ)
  have ha : IsRow 7 A := fun _ => letter_product_star (letter_pow hr.pow_eq_one)
    (letter_pow hr.pow_eq_one)
  have hb : IsRow 7 B := fun _ => one_pow _
  have same : rowSum A = rowSum B := by
    have e : rowSum B = 2 := by simp [B, rowSum]
    rw [e, ← two, rowSum, Fintype.sum_prod_type, ← sum_coe_sort S R, star_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_mul]
  refine ⟨size, ?_⟩
  intro d ne
  have nz : R d ≠ 1 := by
    intro h
    apply ne
    exact Fin.ext (hr.pow_inj d.isLt (Fin.isLt (0 : Fin 7)) (h.trans (pow_zero _).symm))
  have count := Interval.compare_occurrences (by decide : Nat.Prime 7) ha hb same
    (letter_pow (j := d.val) hr.pow_eq_one)
  have empty : occurrences B (R d) = 0 := by simp [occurrences, B, Ne.symm nz]
  have occ : occurrences A (R d) = (S.filter fun i => i + d ∈ S).card := by
    rw [occurrences, card_filter, Fintype.sum_prod_type, card_filter]
    simp only [A, R, shift]
    rw [← sum_coe_sort S (fun i => if i + d ∈ S then 1 else 0)]
    apply sum_congr rfl
    intro i _
    rw [sum_coe_sort S (fun j => if j = i.val + d then 1 else 0), sum_ite_eq']
  rw [occ, empty, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, size] at count
  omega

/-- Two consecutive steps of one size would repeat a directed difference. -/
theorem DifferenceTriple.no_progression (h : DifferenceTriple S)
    {x d : Fin 7} (ne : d ≠ 0) (hx : x ∈ S) (hy : x + d ∈ S) : x + d + d ∉ S := by
  intro hz
  have one := card_le_one_iff.mp (h.2 d ne).le (mem_filter.mpr ⟨hx, hy⟩)
    (mem_filter.mpr ⟨hy, hz⟩)
  exact ne (add_left_cancel (one.symm.trans (add_zero x).symm))

private theorem third_choice (h : DifferenceTriple S) {x d e : Fin 7}
    (hx : x ∈ S) (hy : x + d ∈ S) (hz : x + e ∈ S)
    (nd : d ≠ 0) (ne : e ≠ 0) (diff : d ≠ e) : e = 3 * d ∨ e = 5 * d := by
  have test : ∀ a b : Fin 7, a ≠ 0 → b ≠ 0 → a ≠ b → b + a ≠ 0 →
      a + a ≠ b → b + b ≠ a → b = 3 * a ∨ b = 5 * a := by decide
  refine test d e nd ne diff ?_ ?_ ?_
  · intro opp
    have eq : x + e + d = x := by rw [add_assoc, opp, add_zero]
    exact h.no_progression nd hz (by rwa [eq]) (by rwa [eq])
  · intro twice
    exact h.no_progression nd hx hy (by rwa [add_assoc, twice])
  intro twice
  exact h.no_progression ne hx hz (by rwa [add_assoc, twice])

/-- Translation and the choice of a generator give the pattern `{0,1,3}`.
Reflect the first two exponents when the third normalized exponent is five. -/
theorem DifferenceTriple.shape (h : DifferenceTriple S) :
    ∃ x d : Fin 7, d ≠ 0 ∧ S = {x, x + d, x + 3 * d} := by
  obtain ⟨x, y, z, xy, xz, yz, eq⟩ := card_eq_three.mp h.1
  let d := y - x
  let e := z - x
  have nd : d ≠ 0 := sub_ne_zero.mpr xy.symm
  have ne : e ≠ 0 := sub_ne_zero.mpr xz.symm
  have hd : x + d = y := add_sub_cancel _ _
  have he : x + e = z := add_sub_cancel _ _
  have diff : d ≠ e := fun a => yz (by rw [← hd, ← he, a])
  have choices := third_choice (x := x) h (by simp [eq]) (by simp [hd, eq])
    (by simp [he, eq]) nd ne diff
  rw [← hd, ← he] at eq
  rcases choices with three | five
  · exact ⟨x, d, nd, by rw [eq, three]⟩
  have reflect : ∀ u : Fin 7, u + 3 * -u = 5 * u := by decide
  exact ⟨x + d, -d, neg_ne_zero.mpr nd, by
    rw [eq, five, add_neg_cancel_right, add_assoc, reflect, insert_comm]⟩

end ConductorDescent.SmallNorm
