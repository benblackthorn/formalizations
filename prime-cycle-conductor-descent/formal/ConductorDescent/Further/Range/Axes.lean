module

public import ConductorDescent.Further.Range.BoxPower
import Mathlib.Tactic.IntervalCases

/-!
# Prime orders on the two axes

In a rectangle of ratios inside the qr-th roots, a product of
order q occurs in just one column. A product of order r occurs
in just one row. If both axes meet the rectangle, their common
point is one and uses another base cycle.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval Finset
open scoped Classical

universe u

variable {k p q r : ℕ} {G : Type u} {A B : G → ℂ} {S T : Finset G}

private noncomputable def axis (A : G → ℂ) (r : ℕ) (S T : Finset G) :=
  S.filter fun x => ∃ y ∈ T, A x ^ r = A y ^ r

private theorem axis_bound (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r)
    (left : Block A q S) (right : Block A r T) : (axis A r S T).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx z hz
  obtain ⟨u, y, v, h⟩ := mem_filter.mp hx
  obtain ⟨u', y', v', e⟩ := mem_filter.mp hz
  apply left.1 u u'
  exact equal_powers ((Nat.coprime_primes qp rp).mpr diff) qp.pos (left.2 _ u _ u')
    (h.trans ((right.2 _ v _ v').trans e.symm))

private theorem axis_mem {x y : G} (hx : x ∈ S) (hy : y ∈ T) (right : Block A r T) :
    x ∈ axis A r S T ↔ A x ^ r = A y ^ r := by
  constructor
  · intro k
    obtain ⟨_, z, hz, eq⟩ := mem_filter.mp k
    exact eq.trans (right.2 _ hz _ hy)
  exact fun h => mem_filter.mpr ⟨hx, y, hy, h⟩

private theorem prime_axis (qp : q.Prime) (rp : r.Prime) {z : ℂ}
    (hz : z ^ (q * r) = 1) (bad : ¬Charged z) :
    z ^ q = 1 ∨ z ^ r = 1 := by
  obtain ⟨m, mp, eq, ne⟩ := prime_of_not_charged bad
  have dvd : m ∣ q * r := by
    by_contra h
    exact ne (coprime_roots (mp.coprime_iff_not_dvd.mpr h) eq hz)
  rcases mp.dvd_mul.mp dvd with d | d
  · exact .inl ((Nat.prime_dvd_prime_iff_eq mp qp).mp d ▸ eq)
  exact .inr ((Nat.prime_dvd_prime_iff_eq mp rp).mp d ▸ eq)

private theorem across (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r)
    (nz : ∀ x, A x ≠ 0) (left : Block A q S) (right : Block A r T)
    (inside : ∀ a ∈ S ×ˢ T, (A a.1 / A a.2) ^ (q * r) = 1) :
    ((S ×ˢ T).filter fun z => ¬Charged (A z.1 / A z.2)) ⊆
      ((S \ axis A r S T) ×ˢ axis A q T S) ∪ (axis A r S T ×ˢ (T \ axis A q T S)) := by
  rintro ⟨x, y⟩ h
  obtain ⟨hit, bad⟩ := mem_filter.mp h
  obtain ⟨hx, hy⟩ := mem_product.mp hit
  have ne : A x ≠ A y := fun e =>
    bad fun _ _ _ => (div_eq_one_iff_eq (nz y)).mpr e
  have miss (eqr : A x ^ r = A y ^ r) (eqq : A x ^ q = A y ^ q) : False :=
    ne (equal_powers ((Nat.coprime_primes qp rp).mpr diff) qp.pos eqq eqr)
  have axes := prime_axis qp rp (inside _ hit) bad
  simp only [mem_union, mem_product, mem_sdiff, axis_mem hx hy right, axis_mem hy hx left]
  rcases axes with hxq | hxr
  · have h := (div_eq_one_iff_eq (pow_ne_zero q (nz y))).mp ((div_pow _ _ _).symm.trans hxq)
    exact .inl ⟨⟨hx, fun e => miss e h⟩, h.symm⟩
  have h := (div_eq_one_iff_eq (pow_ne_zero r (nz y))).mp ((div_pow _ _ _).symm.trans hxr)
  exact .inr ⟨h, hy, fun e => miss h e.symm⟩

/-- The number of products of nontrivial prime order is at most the sum
of the two side lengths, less two. -/
theorem pure_bound (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r)
    (nz : ∀ x, A x ≠ 0) (left : Block A q S) (right : Block A r T)
    (hs : 2 ≤ S.card) (ht : 2 ≤ T.card) :
    ((S ×ˢ T).filter fun z => ¬Charged (A z.1 / A z.2)).card + 2 ≤ S.card + T.card := by
  by_cases inside : ∀ a ∈ S ×ˢ T, (A a.1 / A a.2) ^ (q * r) = 1
  · have cap := (card_le_card (across qp rp diff nz left right inside)).trans
      (card_union_le _ _)
    rw [card_product, card_product,
      card_sdiff_of_subset (show axis A r S T ⊆ S from filter_subset _ _),
      card_sdiff_of_subset (show axis A q T S ⊆ T from filter_subset _ _)] at cap
    have ax := axis_bound qp rp diff left right
    have ay := axis_bound rp qp diff.symm right left
    interval_cases i : (axis A r S T).card <;> interval_cases j : (axis A q T S).card <;>
      simp only [mul_zero, zero_mul, mul_one, one_mul] at cap <;> omega
  push Not at inside
  obtain ⟨z, hz, out⟩ := inside
  have := off_subgroup qp rp diff nz left right hz out
  omega

/-- If the two blocks share no letter, the two axes cannot both
meet their rectangle. Only the longer side may be lost. -/
theorem pure_if_apart (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r)
    (nz : ∀ x, A x ≠ 0) (left : Block A q S) (right : Block A r T)
    (ht : 1 ≤ T.card) (st : S.card ≤ T.card)
    (apart : ∀ x ∈ S, ∀ y ∈ T, A x ≠ A y) :
    ((S ×ˢ T).filter fun z => ¬Charged (A z.1 / A z.2)).card ≤ T.card := by
  by_cases inside : ∀ a ∈ S ×ˢ T, (A a.1 / A a.2) ^ (q * r) = 1
  · have empty : axis A r S T = ∅ ∨ axis A q T S = ∅ := by
      by_contra! both
      obtain ⟨x, hx⟩ := both.1
      obtain ⟨y, hy⟩ := both.2
      have sx := (mem_filter.mp hx).1
      have ty := (mem_filter.mp hy).1
      exact apart x sx y ty (equal_powers ((Nat.coprime_primes qp rp).mpr diff) qp.pos
        ((axis_mem ty sx left).mp hy).symm ((axis_mem sx ty right).mp hx))
    have cap := (card_le_card (across qp rp diff nz left right inside)).trans
      (card_union_le _ _)
    rw [card_product, card_product] at cap
    rcases empty with l | r
    · rw [l, card_empty, sdiff_empty, zero_mul, add_zero] at cap
      exact (cap.trans (Nat.mul_le_mul_left _ (axis_bound rp qp diff.symm right left))).trans
        (by simpa using st)
    rw [r, card_empty, sdiff_empty, mul_zero, zero_add] at cap
    simpa using cap.trans (Nat.mul_le_mul_right _ (axis_bound qp rp diff left right))
  push Not at inside
  obtain ⟨z, hz, out⟩ := inside
  exact (off_subgroup qp rp diff nz left right hz out).trans ht

theorem charge_strict (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r)
    (nz : ∀ x, A x ≠ 0) (left : Block A q S) (right : Block A r T)
    (hs : 2 ≤ S.card) (ht : 2 ≤ T.card) :
    (S.card - 1) * (T.card - 1) <
      ((S ×ˢ T).filter fun z => Charged (A z.1 / A z.2)).card := by
  have cap := pure_bound qp rp diff nz left right hs ht
  have total := card_filter_add_card_filter_not
    (s := S ×ˢ T) (fun z => Charged (A z.1 / A z.2))
  rw [card_product] at total
  have l := Nat.mul_le_mul_left S.card ht
  have r := Nat.mul_le_mul_right T.card hs
  rw [Nat.mul_sub, Nat.sub_mul, mul_one, one_mul]
  omega


end ConductorDescent.Further.Range
