module

public import RFT31SixSiteStatement
public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.Combinatorics.Pigeonhole

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Six

open scoped Pointwise

variable {J K : Finset Site}

theorem products {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a+b ≤ 6) :
    a*b < (a+b-1)*2 ∧ a*b ≤ 9 ∧ (8 ≤ a*b → a+b = 6) := by
  have h : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> omega

theorem uniqueGap (hj : J.Nonempty) (hk : K.Nonempty) (hn : J.card+K.card ≤ 6) :
    ∃ p ∈ J ×ˢ K, ∀ q ∈ J ×ˢ K, gap q = gap p → q = p := by
  let D := (J ×ˢ K).image gap
  have hm : J + K.image Neg.neg ⊆ D := by
    intro h hh
    obtain ⟨x,hx,y,hy,he⟩ := Finset.mem_add.mp hh
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨(x,t),Finset.mem_product.mpr ⟨hx,ht⟩,
      by change x-t = h; rw [sub_eq_add_neg, he]⟩
  have hc := (ZMod.cauchy_davenport (by decide : Nat.Prime 13) hj
    (hk.image Neg.neg)).trans (Finset.card_le_card hm)
  rw [Finset.card_image_of_injective _ neg_injective] at hc
  have hs : (J ×ˢ K).card < D.card*2 := by
    rw [Finset.card_product]
    have hr := (products (Finset.card_pos.mpr hj) (Finset.card_pos.mpr hk) hn).1
    omega
  obtain ⟨h,hh,hl⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul (f := gap) hs
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hh
  refine ⟨p,hp,?_⟩
  intro q hq he
  exact Finset.card_le_one_iff.mp (Nat.le_of_lt_succ hl)
    (Finset.mem_filter.mpr ⟨hq,he⟩) (Finset.mem_filter.mpr ⟨hp,rfl⟩)

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Six
