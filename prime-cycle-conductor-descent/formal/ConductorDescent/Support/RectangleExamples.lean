module

public import ConductorDescent.Statements.CrossingRectangles
public import ConductorDescent.OrderFive.Exponents
import ConductorDescent.Examples
import ConductorDescent.Support.Rectangles
import ConductorDescent.Support.Cycles.Lists
import ConductorDescent.Interval.ListCycles
import Mathlib.Tactic.NormNum.Prime

/-!
# A split pair at order five and a triangle meeting a pentagon
-/

public section

namespace ConductorDescent.Examples

open Boundary Finset
open scoped Classical

local notation "Five" => Multiplicative (ZMod 5)

private theorem five_lags : ∃ L, LagLists 15 first second L := by
  have f (t : Five) : ∃ R, t ≠ 1 → Decomposes 15 (rowBag (correctedList first second t)) R := by
    by_cases e : t = 1
    · exact ⟨[], fun ne => (ne e).elim⟩
    have c : Fintype.card Five = 5 := by rw [Fintype.card_multiplicative, ZMod.card]
    have cy := Interval.corrected_cycles (p := 3) (by decide : Odd 15) (by norm_num)
      (Or.inl ⟨rfl, c.le⟩) order_five_at_root.1 e
    obtain ⟨R, hr⟩ := cy.decomposes
    exact ⟨R, fun _ => hr⟩
  choose L h using f
  exact ⟨L, h⟩

/-- Opposite lags give conjugate lists. This uses all four nonidentity lags. -/
theorem five_inverse_images :
    ∃ L, LagLists 15 first second L ∧
      Even (∑ t ∈ univ.erase (1 : Five), (imagesAt 15 3 (L t)).card) ∧
      imagesAt 15 3 (L (Multiplicative.ofAdd 1)⁻¹) =
        (imagesAt 15 3 (L (Multiplicative.ofAdd 1))).map star := by
  have p := order_five_at_root.1
  obtain ⟨L, lag⟩ := five_lags
  have h := deletion_energy Five 15 3 (by decide) (by decide) (by decide) (by decide)
    first second p.1 p.2.1 L lag
  have odd : Odd (Fintype.card Five) := by rw [Fintype.card_multiplicative, ZMod.card]; decide
  obtain ⟨M, hm, e, rev⟩ := h.2.2 odd
  exact ⟨M, hm, e, rev _ (by decide)⟩

/-- The two added ones each occupy a different base cycle. -/
theorem five_base_cycles :
    ∃ R, Decomposes 15 (rowBag (correctedList first second (Multiplicative.ofAdd 1))) R ∧
      2 ≤ (R.filter fun c => decide (1 ∈ cycleBag c.1 c.2)).length := by
  obtain ⟨L, lag⟩ := five_lags
  let t : Five := Multiplicative.ofAdd 1
  have h := lag t (by decide)
  refine ⟨_, h, ?_⟩
  rw [← (base_cycles 15 (by decide) (by decide) _ _ h).1]
  rw [rowBag, Multiset.count_map]
  change 2 ≤ (univ.filter fun x => 1 = correctedList first second t x).card
  let i : Option Five ⊕ Option Five := .inl none
  let j : Option Five ⊕ Option Five := .inr none
  have sub : {i, j} ⊆ (univ.filter fun x => 1 = correctedList first second t x) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  exact le_trans (by simp [i, j]) (card_le_card sub)

private theorem singleton (x : Five) (q : ℕ) : CycleBlock first q {x} := by
  simp [CycleBlock]

/-- Two singleton blocks give one directed crossing across all nonidentity lags. -/
theorem five_crossing :
    let S : Finset Five := {1}
    let T : Finset Five := {Multiplicative.ofAdd 1}
    (∑ t ∈ univ.erase (1 : Five), (directedEdge S T t).card) = 1 ∧
      ∃ L, LagLists 15 first second L ∧
        ((ratioList (S.image first) (T.image first)).filter compositeOrder).card ≤
          ∑ t ∈ univ.erase (1 : Five),
            ((L t).filter fun c => decide (1 ∉ cycleBag c.1 c.2)).length := by
  intro S T
  have d : Disjoint S T := by decide
  obtain ⟨L, lag⟩ := five_lags
  have p := order_five_at_root.1
  have h := crossing_cost Five 15 3 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) first second p.1 p.2.1 S T d (singleton _ _) (singleton _ _)
  refine ⟨?_, L, lag, h.2 L lag⟩
  simpa [S, T] using (edge_bounds.{0, 0}.2 Five S T d).1


private theorem two_roots {p : ℕ} (pp : p.Prime) :
    CycleBlock id p {1, root p} ∧ (∀ x ∈ ({1, root p} : Finset ℂ), x ∈ roots p) ∧
      ({1, root p} : Finset ℂ).card = 2 := by
  have prim := root_primitive p pp.ne_zero
  have ne : 1 ≠ root p := (prim.ne_one pp.one_lt).symm
  have h (x : ℂ) (hx : x ∈ ({1, root p} : Finset ℂ)) : x ^ p = 1 := by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact one_pow _
    · exact prim.pow_eq_one
  exact ⟨⟨⟨1, by simp⟩, Set.injOn_id _, fun x hx y hy => (h x hx).trans (h y hy).symm⟩,
    h, by simp [ne]⟩

/-- Two two-site blocks with a shared letter have at least one composite product. -/
theorem three_five_rectangle :
    1 ≤ ((ratioList {1, root 3} {1, root 5}).filter compositeOrder).card := by
  obtain ⟨s, hs, sz⟩ := two_roots (by decide : Nat.Prime 3)
  obtain ⟨t, ht, tz⟩ := two_roots (by decide : Nat.Prime 5)
  have h := rectangle_orders 15 3 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) _ _ s t
    (fun x hx => letter_of_dvd (by decide : 3 ∣ 15) (hs x hx))
    (fun y hy => letter_of_dvd (by decide : 5 ∣ 15) (ht y hy))
  simpa [sz, tz] using h.2.2.1

/-- The punctured triangle and the translated pentagon attain the bound. -/
theorem four_composites :
    ∃ S T : Finset ℂ, (∀ z, z ∈ S ↔ z ∈ roots 3 ∧ z ≠ 1) ∧
      (∀ z, z ∈ T ↔ ∃ w ∈ roots 5, z = root 3 * w) ∧
      ((ratioList S T).filter compositeOrder).card = 4 := by
  have p := root_primitive 3 (by decide)
  exact sharp_rectangle 3 5 (by decide) (by decide) (by decide) _ p.pow_eq_one
    (p.ne_one (by decide))

end ConductorDescent.Examples
