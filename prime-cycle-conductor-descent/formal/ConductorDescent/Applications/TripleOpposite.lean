module

public import ConductorDescent.Applications.TripleCatalog
import Mathlib.Algebra.Field.ZMod

/-!
# No opposite pairs among balanced ternary partitions

Rescaling the lag by a unit permutes the candidate keys.
Opposite measurements would force equal minimum keys with
opposite signs, contradicted by the order and sign checks.
-/

public section

namespace ConductorDescent.Triples

open OddCatalog

/-- Measurements agree after negation, exchange and independent dilations. -/
@[expose]
def Opposed (X Y : Record) : Prop :=
  ∃ a b : ZMod 29, a ≠ 0 ∧ b ≠ 0 ∧
    ∀ c t, measure X c (a * t) = -measure Y (!c) (b * t)

variable {i j : ℕ} {X Y : Record}

theorem Opposed.symm (h : Opposed X Y) : Opposed Y X := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  refine ⟨b, a, hb, ha, fun c t => ?_⟩
  rw [h, Bool.not_not, neg_neg]

theorem Opposed.key (h : Opposed X Y) {d : ZMod 29} (hd : d ≠ 0) (e : Bool) :
    ∃ r : ZMod 29, r ≠ 0 ∧ Triples.key X r (!e) = Triples.key Y d e := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨a, b, ha, hb, h⟩ := h
  let r := b⁻¹ * d
  have hr : r ≠ 0 := mul_ne_zero (inv_ne_zero hb) hd
  have he : b * r = d := mul_inv_cancel_left₀ hb _
  have hx (c : Bool) (t : ZMod 29) :
      oriented X (!e) c ((a * r) * t) = oriented Y e c (d * t) := by
    rw [mul_assoc a r t, ← he, mul_assoc b r t, oriented, oriented]
    cases e <;> simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true,
      ite_false, h, Bool.not_not, neg_neg]
  refine ⟨a * r, mul_ne_zero ha hr, rank_congr ?_⟩
  intro n _
  rw [test, test, hx]

private theorem compare (hi : i < rows) (hj : j < rows) (h : Opposed (item i) (item j)) :
    primary i ≤ primary j ∧ (label i = label j → primary i < primary j) := by
  obtain ⟨d, hd, he⟩ := primary_eq hj
  obtain ⟨r, hr, hx⟩ := h.key hd (label j)
  rw [he, ← hx]
  refine ⟨minimal hi hr _, fun hs => ?_⟩
  rw [← hs]
  exact (optimal hi hr).2

theorem not_opposed (hx : X ∈ catalog) (hy : Y ∈ catalog) : ¬Opposed X Y := by
  rw [← catalog_eq, Finset.mem_image] at hx hy
  obtain ⟨i, hi, rfl⟩ := hx
  obtain ⟨j, hj, rfl⟩ := hy
  rw [Finset.mem_range] at hi hj
  intro h
  obtain ⟨he, hh⟩ := compare hi hj h
  have hl := (compare hj hi h.symm).1
  exact (hh (primary_sign hi hj (le_antisymm he hl))).not_ge hl

end ConductorDescent.Triples
