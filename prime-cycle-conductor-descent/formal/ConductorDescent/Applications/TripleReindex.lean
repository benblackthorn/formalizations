module

public import ConductorDescent.Applications.TripleOpposite
import Mathlib.Algebra.Field.ZMod

/-!
# Removing the affine normalization

The two masks and their complement must undergo the same
coordinate change. Both measurements then read the old
ones at the dilated lag, independently of the translation.
-/

public section

namespace ConductorDescent.Triples

open OddCatalog

/-- Simultaneous affine pullback preserving the marking. -/
@[expose]
def reindex (a b : ZMod 29) (X : Record) : Record :=
  ((pull a b X.1.1, pull a b X.1.2), X.2)

variable {X Y : Record} {a : ZMod 29}

theorem pick_reindex (a b : ZMod 29) (X : Record) (n : ℕ) :
    pick (reindex a b X) n = pull a b (pick X n) := by
  by_cases h₁ : (X.2 + n) % 3 = 0
  · simp only [pick, reindex, part, h₁, ite_true]
  by_cases h₂ : (X.2 + n) % 3 = 1
  · simp [pick, reindex, part, h₂]
  ext x
  simp only [pick, reindex, part, h₁, h₂, ite_false, Finset.mem_compl,
    Finset.mem_union, pull_mem]

theorem measure_reindex (ha : a ≠ 0) (b : ZMod 29) (X : Record) (c : Bool) (t : ZMod 29) :
    measure (reindex a b X) c t = measure X c (a * t) := by
  have he (S : Part) : (pull a b S)ᶜ = pull a b Sᶜ := by
    ext x
    simp only [Finset.mem_compl, pull_mem]
  rw [measure, measure]
  split
  · rw [pick_reindex, he, edge_pull ha]
  rw [pick_reindex, pick_reindex, edge_pull ha]

theorem representation (h : Admits X.1.1 X.1.2) (hx : X.2 < 3) :
    ∃ a b : ZMod 29, ∃ Z ∈ catalog, a ≠ 0 ∧ reindex a b Z = X := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have ht : Tiny X.1.1 := h.sizes.elim (fun he => .inl he.1)
    (fun he => .inr (he.imp And.left And.left))
  obtain ⟨i, hi, a, b, ha, he⟩ := ht.cover
  let Z := reindex a⁻¹ (-(a⁻¹ * b)) X
  refine ⟨a, b, Z, ?_, ha, ?_⟩
  · rw [mem_catalog]
    refine ⟨?_, h.pullback (inv_ne_zero ha) _, hx⟩
    change Reduced (pull _ _ X.1.1)
    rw [← he, pull_twice, mul_neg, mul_inv_cancel_left₀ ha, neg_add_cancel,
      mul_inv_cancel₀ ha, pull_id]
    exact seed_reduced hi
  simp only [Z, reindex, pull_twice, inv_mul_cancel₀ ha, add_neg_cancel, pull_id]

theorem separation (hx : Admits X.1.1 X.1.2) (hy : Admits Y.1.1 Y.1.2)
    (hr : X.2 < 3) (hs : Y.2 < 3) :
    ¬∀ c t, measure X c t = -measure Y (!c) t := by
  obtain ⟨a, b, Z, hz, ha, rfl⟩ := representation hx hr
  obtain ⟨d, e, W, hw, hd, rfl⟩ := representation hy hs
  intro h
  apply not_opposed hz hw
  refine ⟨a, d, ha, hd, fun c t => ?_⟩
  simpa only [measure_reindex ha, measure_reindex hd] using h c t

end ConductorDescent.Triples
