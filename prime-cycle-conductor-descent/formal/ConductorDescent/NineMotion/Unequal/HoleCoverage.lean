module

public import ConductorDescent.NineMotion.Unequal.HoleFamily
public import ConductorDescent.Applications.TripleOrbits
import Mathlib.Data.Finset.Powerset

/-!
# Coverage of the centered hole sets

The 4914 masks are distinct and centered. Their translates
exhaust the binomial coefficients for four and five sites.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

open OddCatalog Triples Finset

/-- The holes at one address. -/
@[expose]
def holesAt (i : ℕ) : Part := read hole i

private theorem verified : (walk 30 hole (fun _ => 1) 29 4 |||
    walk 30 hole (fun _ => 1) 29 5) = 2 ^ 4914 - 1 ∧
    walk 29 hole id 29 0 &&& (2 ^ 4914 - 1) = 2 ^ 4914 - 1 ∧
    gt (fun j => hole j >>> 1) hole 29 = 2 ^ 4913 - 1 := by decide +kernel

variable {H : Part} {i j : ℕ}

private theorem narrow (hi : i < 4914) : i < width := hi.trans_le (by decide)

theorem hole_size (hi : i < 4914) : (holesAt i).card = 4 ∨ (holesAt i).card = 5 := by
  have ht := DigitCheck.mask_bit hi
  change (2 ^ 4914 - 1).testBit i = true at ht
  rw [← verified.1, Nat.testBit_or, Bool.or_eq_true, bit_size (narrow hi) (by decide),
    bit_size (narrow hi) (by decide)] at ht
  exact ht

theorem hole_center (hi : i < 4914) : ∑ x ∈ holesAt i, x = 0 := by
  apply bit_center (narrow hi)
  have ht := DigitCheck.mask_bit hi
  change (2 ^ 4914 - 1).testBit i = true at ht
  rw [← verified.2.1, Nat.testBit_and, Bool.and_eq_true] at ht
  exact ht.1

private theorem step (hi : i+1 < 4914) : index (holesAt i) < index (holesAt (i+1)) := by
  have ht : (2 ^ 4913 - 1).testBit i = true := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
  rw [← verified.2.2, gt_bit (narrow (by omega)), index_read] at ht
  simp only [Nat.testBit_shiftRight, Nat.add_comm 1 i, index_read] at ht
  exact ht

private theorem strict (h : i < j) (hj : j < 4914) : index (holesAt i) < index (holesAt j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hl | rfl
    · exact (ih hl (by omega)).trans (step hj)
    exact step hj

private theorem inj (hi : i < 4914) (hj : j < 4914) (he : holesAt i = holesAt j) : i = j := by
  rcases lt_trichotomy i j with hl | h | hl
  · exact ((strict hl hj).ne (congrArg index he)).elim
  · exact h
  exact ((strict hl hi).ne (congrArg index he.symm)).elim

private def domain (m : ℕ) := range m ×ˢ (univ : Part)

private def move (x : ℕ × ZMod 29) := pull 1 x.2 (holesAt x.1)

private theorem address {m : ℕ} {x : ℕ × ZMod 29} (h : x ∈ domain m) : x.1 < m := by
  rw [domain, mem_product, mem_range] at h
  exact h.1

private theorem move_inj (m : ℕ) (hm : m = 4914) : Set.InjOn move ↑(domain m) := by
  intro x hx y hy he
  have hi := (address hx).trans_le hm.le
  have hj := (address hy).trans_le hm.le
  have hg := congrArg (pull 1 (-y.2)) he
  unfold move at hg
  simp only [pull_twice, one_mul, neg_add_cancel, pull_id] at hg
  have ht : Tiny (holesAt x.1) := (hole_size hi).imp_right Or.inl
  have hb := ht.origin (by decide) (hole_center hi) (hole_center hj) hg
  rw [hb, pull_id] at hg
  rw [neg_add_eq_zero] at hb
  exact Prod.ext (inj hi hj hg) hb.symm

private def family := (univ : Part).powersetCard 4 ∪ univ.powersetCard 5

private theorem member (h : H.card = 4 ∨ H.card = 5) : H ∈ family := by
  simpa only [family, mem_union, mem_powersetCard, subset_univ, true_and] using h

private theorem whole (m : ℕ) (hm : m = 4914) : (domain m).image move = family := by
  apply eq_of_subset_of_card_le
  · intro H hH
    rw [mem_image] at hH
    obtain ⟨x, hx, rfl⟩ := hH
    apply member
    rw [move, pull_card (by decide : (1 : ZMod 29) ≠ 0)]
    exact hole_size ((address hx).trans_le hm.le)
  rw [card_image_of_injOn (move_inj m hm), domain, card_product, card_range, card_univ,
    ZMod.card, hm]
  refine (card_union_le _ _).trans ?_
  rw [card_powersetCard, card_powersetCard, card_univ, ZMod.card]
  decide +kernel

theorem cover_holes (h : H.card = 4 ∨ H.card = 5) :
    ∃ i < 4914, ∃ b, pull 1 b (holesAt i) = H := by
  have hm := member h
  generalize ha : (4914 : ℕ) = m
  rw [← whole m ha.symm] at hm
  rw [mem_image] at hm
  obtain ⟨x, hx, he⟩ := hm
  exact ⟨x.1, address hx, x.2, he⟩

theorem centered_holes (h : H.card = 4 ∨ H.card = 5) (hc : ∑ x ∈ H, x = 0) :
    ∃ i < 4914, holesAt i = H := by
  obtain ⟨i, hi, b, he⟩ := cover_holes h
  have ht : Tiny (holesAt i) := (hole_size hi).imp_right Or.inl
  obtain rfl := ht.origin (by decide) (hole_center hi) hc he
  rw [pull_id] at he
  exact ⟨i, hi, he⟩

end ConductorDescent.NineMotion.Unequal
