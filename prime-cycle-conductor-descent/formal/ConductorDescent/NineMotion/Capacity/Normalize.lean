module

public import ConductorDescent.NineMotion.Capacity.Closure
public import ConductorDescent.NineMotion.TwoProducts
import ConductorDescent.Applications.ReflectedCounts
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Excluding two products of three pentagons each

Reflecting both ends and exchanging them preserves each product.
We may therefore put the smaller mask second in each product. A
common affine change on the differences normalizes nine missing
lags. Independent translations then center both smaller masks.
-/

public section

namespace ConductorDescent.NineMotion.Capacity

open OddCatalog Triples Finset

variable {a : ZMod 29} {S T U V E : Part} {p q r s : ℕ}

theorem change_count (ha : a ≠ 0) (b c t : ZMod 29) (S T : Part) :
    differenceCount (pull a (b+c) S) (pull a c T) t = differenceCount S T (a*t+b) := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have eq (x : ZMod 29 × ZMod 29) :
      a*x.1+(b+c) - (a*x.2+c) = a*(x.1-x.2)+b := by ring
  apply card_bij (fun x _ => (a*x.1+(b+c), a*x.2+c))
  · intro x hx
    obtain ⟨⟨hl, hr⟩, he⟩ := mem_differenceFibre.mp hx
    exact mem_differenceFibre.mpr ⟨⟨pull_mem.mp hl, pull_mem.mp hr⟩,
      (eq x).trans (by rw [he])⟩
  · intro x _ y _ he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    exact Prod.ext (mul_left_cancel₀ ha (add_right_cancel h₁))
      (mul_left_cancel₀ ha (add_right_cancel h₂))
  intro y hy
  obtain ⟨⟨hl, hr⟩, he⟩ := mem_differenceFibre.mp hy
  let x := ((y.1-(b+c))/a, (y.2-c)/a)
  have hx : a*x.1+(b+c) = y.1 := by dsimp [x]; rw [mul_div_cancel₀ _ ha, sub_add_cancel]
  have hz : a*x.2+c = y.2 := by dsimp [x]; rw [mul_div_cancel₀ _ ha, sub_add_cancel]
  have hd := eq x
  rw [hx, hz, he] at hd
  exact ⟨x, mem_differenceFibre.mpr ⟨⟨pull_mem.mpr (by rwa [hx]),
    pull_mem.mpr (by rwa [hz])⟩, mul_left_cancel₀ ha (add_right_cancel hd.symm)⟩,
    Prod.ext hx hz⟩

private theorem orient (h : ProductSize S T p q) (hp : p + q = 3) :
    ∃ B A : Part, (A.card = 4 ∨ A.card = 5) ∧ 9 ≤ B.card ∧ 14 ≤ A.card + B.card ∧
      ∀ t, differenceCount B A t = differenceCount S T t := by
  obtain ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅, h₆⟩, h₇, _⟩ := h
  by_cases h : p = 2
  · exact ⟨S, T, by omega, by omega, by omega, fun _ => rfl⟩
  refine ⟨reflectedMask 0 T, reflectedMask 0 S, ?_, ?_, ?_, reflect_table 0 _ _⟩
  all_goals simp only [reflected_size]; omega

private theorem side (h : ProductSize S T p q) (hp : p + q = 3)
    (he : differenceSet S T ⊆ E) (ha : a ≠ 0) (b : ZMod 29) :
    ∃ B u d, Side (pull a b E) B u d ∧
      ∀ t, differenceCount B (smallMask u d) t = differenceCount S T (a*t+b) := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨B, A, hs, hl, hh, hc⟩ := orient h hp
  have ht : Tiny A := hs.imp_right Or.inl
  obtain ⟨u, hu, w, z, hw, hz⟩ := ht.cover
  let c := -z/w
  let d := (w*a).val
  have hd := mul_ne_zero hw ha
  have h₀ : d ≠ 0 := mt (ZMod.val_eq_zero _).mp hd
  have hm : smallMask u d = pull a c A := by
    rw [smallMask, show (d : ZMod 29) = w*a from ZMod.natCast_zmod_val _, ← hz,
      pull_twice, show w*c = -z from mul_div_cancel₀ _ hw, neg_add_cancel]
  have h₁ := pull_card hw z (seed u)
  rw [hz] at h₁
  have h₂ := nine hu
  have h₃ : u < 183 := by omega
  have h₄ (t : ZMod 29) :
      differenceCount (pull a (b+c) B) (smallMask u d) t = differenceCount S T (a*t+b) := by
    rw [hm, change_count ha, hc]
  refine ⟨_, u, d, ⟨h₃, Nat.pos_of_ne_zero h₀, (w*a).val_lt, ?_, ?_, ?_⟩, h₄⟩
  · rw [hm, pull_card ha]
    omega
  · rw [hm, pull_card ha, pull_card ha]
    split <;> omega
  intro t h
  apply pull_mem.mpr
  apply he
  rw [← differenceCount_pos, ← h₄]
  exact differenceCount_pos.mpr h

private theorem area (h : ProductSize S T p q) (hp : p + q = 3) : S.card * T.card ≤ 50 := by
  have h₁ := h.first.pos
  have h₂ := h.second.pos
  refine (Nat.mul_le_mul h.first.upper h.second.upper).trans ?_
  rcases (show p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 1 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals decide

/-- Each product has one single and one double weight. -/
theorem no_three_three (h : ProductSize S T p q) (k : ProductSize U V r s)
    (hp : p + q = 3) (hr : r + s = 3)
    (hc : ∀ t, 5 ∣ differenceCount S T t + differenceCount U V t) : False := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  let E := differenceSet S T ∪ differenceSet U V
  have hh := joint_support hc
  have hx := area h hp
  have hy := area k hr
  have hl : 9 ≤ Eᶜ.card := by rw [card_compl, ZMod.card]; unfold E; omega
  obtain ⟨H, he, hH⟩ := exists_subset_card_eq hl
  obtain ⟨j, hj, w, z, hw, hz⟩ := Tiny.cover (show Tiny H from .inr (.inr hH))
  have hn : (seed j).card = 9 := by rw [← pull_card hw z, hz, hH]
  let a := w⁻¹
  let b := -z/w
  have ha : a ≠ 0 := inv_ne_zero hw
  have hm : pull a b H = seed j := by
    rw [← hz, pull_twice, show w*b = -z from mul_div_cancel₀ _ hw, neg_add_cancel,
      show w*a = 1 from mul_inv_cancel₀ hw, pull_id]
  have hs : pull a b E ⊆ (seed j)ᶜ := by
    intro x h
    rw [mem_compl, ← hm]
    exact fun hx => mem_compl.mp (he (pull_mem.mp hx)) (pull_mem.mp h)
  obtain ⟨B, u, d, hu, hB⟩ := side h hp (show differenceSet S T ⊆ E from subset_union_left) ha b
  obtain ⟨D, v, e, hv, hD⟩ := side k hr (show differenceSet U V ⊆ E from subset_union_right) ha b
  refine Pool.impossible ⟨hu, hv, ?_⟩ hj hn hs
  intro t ht
  rw [hB, hD]
  apply Nat.le_of_dvd _ (hc _)
  rcases mem_union.mp (pull_mem.mp ht) with hx | hy
  · exact Nat.add_pos_left (differenceCount_pos.mpr hx) _
  exact Nat.add_pos_right _ (differenceCount_pos.mpr hy)

end ConductorDescent.NineMotion.Capacity
