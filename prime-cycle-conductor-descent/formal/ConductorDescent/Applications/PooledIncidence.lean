module

public import ConductorDescent.Applications.PooledIndices
import ConductorDescent.Applications.PlaneRead

/-!
# Counting incidences at singleton endpoints

When every active product has a single slot at both endpoints,
passing from slot pairs to merged products is injective.
-/

public section

namespace ConductorDescent.Pooled

variable {u v : Word} {x : List ℕ} {t r : ℕ} {d : Fin 25}

private theorem unique_site {I J : Type*} [Fintype I] [DecidableEq J] {w : I → J}
    {i j : I} (h : (Finset.univ.filter fun a => w a = w i).card = 1)
    (he : w j = w i) : j = i := by
  classical
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h
  have hi : i = k := Finset.mem_singleton.mp
    (hk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  have hj : j = k := Finset.mem_singleton.mp
    (hk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  exact hj.trans hi.symm

private theorem products_count {I J : Type*} [Fintype I] [DecidableEq J] [Sub J]
    (w : I → J) (z : J) (R : Finset (J × J))
    (hR : R = ((Finset.univ.image w) ×ˢ (Finset.univ.image w)).filter
      (fun p => p.1 - p.2 = z))
    (h : ∀ p ∈ R, (Finset.univ.filter fun a => w a = p.1).card = 1 ∧
      (Finset.univ.filter fun a => w a = p.2).card = 1) :
    (Finset.univ.filter fun p : I × I => w p.1 - w p.2 = z).card = R.card := by
  let S := Finset.univ.filter fun p : I × I => w p.1 - w p.2 = z
  let f (p : I × I) := (w p.1, w p.2)
  have hm (p) (hp : p ∈ S) : f p ∈ R := by
    rw [hR, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨Finset.mem_image_of_mem w (Finset.mem_univ _),
      Finset.mem_image_of_mem w (Finset.mem_univ _)⟩, (Finset.mem_filter.mp hp).2⟩
  have hs : R = S.image f := by
    apply Finset.Subset.antisymm
    · rintro ⟨i, j⟩ he
      rw [hR, Finset.mem_filter, Finset.mem_product] at he
      obtain ⟨⟨hi, hj⟩, hd⟩ := he
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩
    intro _ he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact hm p hp
  rw [hs]
  apply Eq.symm
  apply Finset.card_image_of_injOn
  intro p _ q hq he
  obtain ⟨h₁, h₂⟩ := h _ (hm q hq)
  exact Prod.ext (unique_site (w := w) (i := q.1) (j := p.1) h₁ (Prod.mk.inj he).1)
    (unique_site (w := w) (i := q.2) (j := p.2) h₂ (Prod.mk.inj he).2)

theorem slot_count_eq
    (h : ∀ p ∈ digitProducts u d, number u p.1.val = 1 ∧ number u p.2.val = 1) :
    slotBin u d = (digitProducts u d).card := by
  apply products_count u d (digitProducts u d) rfl
  simpa only [number_val] using! h

private theorem Reading.singletons (h : Reading u v x t) (hr : r < 2)
    (hm : (Plane.unionList (multiple x) (edges x d.val)).testBit t ≠ true) :
    ∀ p ∈ digitProducts (row u v r) d,
      number (row u v r) p.1.val = 1 ∧ number (row u v r) p.2.val = 1 := by
  rintro ⟨i, j⟩ hp
  obtain ⟨hi, hj, hg⟩ := product_mem.mp hp
  have h₁ := h.covers hi
  have h₂ := h.covers hj
  have he := h.active hr hi hj
  by_contra hn
  refine hm (Plane.union_iff.mpr ⟨(r, i.val, j.val), mem_edges.mpr ⟨hr, h₁, h₂, hg⟩, ?_⟩)
  rw [multiple, bit_omit, and_iff_right he]
  intro hh
  rw [Nat.testBit_and, Bool.and_eq_true] at hh
  exact hn ⟨(h.once_bit hr h₁).mp hh.1, (h.once_bit hr h₂).mp hh.2⟩

theorem Reading.single_count (h : Reading u v x t)
    (hm : (Plane.unionList (multiple x) (edges x d.val)).testBit t ≠ true) :
    slotBin u d + slotBin v d = (merged u v d).card := by
  rw [merged_card]
  exact congrArg₂ Nat.add
    (slot_count_eq (h.singletons (r := 0) (by decide) hm))
    (slot_count_eq (h.singletons (r := 1) (by decide) hm))

end ConductorDescent.Pooled
