module

public import ConductorDescent.Interval.GramNoBranch
public import Mathlib.Order.Extension.Well
import Mathlib.Tactic.Ring

/-!
# Integral coordinates for the diagram without branches

Use one coordinate for each edge, taking a difference of its endpoint
coefficients. A vertex of degree d gains another 2−d coordinates
carrying its own coefficient. These are the usual path coordinates
without any need to enumerate the vertices of the path in order.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I]

/-- Coordinates attached to edges and to missing neighbours. -/
abbrev Axis (I : Type u) := (V I × V I) ⊕ (Σ _ : V I, ℕ)

/-- The coordinate of a combination in the path representation. -/
@[expose]
def coordinate (f : V I → ℤ) : Axis I → ℤ :=
  Sum.elim (fun p => f p.1 - f p.2) (fun p => f p.1)

namespace Data

/-- Both orientations of each edge of a diagram. -/
@[expose]
noncomputable def darts (A : Data I) (S : Finset (V I)) :=
  (S ×ˢ S).filter (fun p => A.B p.1 p.2 = -1)

/-- Keep a single orientation of each edge. -/
@[expose]
noncomputable def edges (A : Data I) (S : Finset (V I)) :=
  (A.darts S).filter (fun p => WellOrderingRel p.1 p.2)

/-- The set of coordinates, including the endpoint coordinates. -/
@[expose]
noncomputable def axes (A : Data I) (S : Finset (V I)) : Finset (Axis I) :=
  (A.edges S).disjSum (S.sigma fun x => range (2 - (A.nbr S x).card))

variable {A : Data I} {u : V I} {S : Finset (V I)}

private theorem dart_sum (A : Data I) (S : Finset (V I)) (f : V I × V I → ℤ) :
    ∑ p ∈ A.darts S, f p = ∑ x ∈ S, ∑ y ∈ A.nbr S x, f (x, y) := by
  simp only [darts, nbr, sum_filter, sum_product]

private theorem swap_darts (A : Data I) (S : Finset (V I)) {p : V I × V I}
    (hp : p ∈ A.darts S) : p.swap ∈ A.darts S := by
  obtain ⟨mem, e⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp mem).2, (mem_product.mp mem).1⟩,
    (A.symm _ _).trans e⟩

private theorem split_darts (s : A.Simple u S) (f : V I × V I → ℤ) :
    ∑ p ∈ A.darts S, f p = ∑ p ∈ A.edges S, (f p + f p.swap) := by
  let rel := fun p : V I × V I => WellOrderingRel p.1 p.2
  rw [← sum_filter_add_sum_filter_not (A.darts S) rel, sum_add_distrib]
  apply congrArg ((∑ p ∈ A.edges S, f p) + ·)
  apply sum_bij (fun p _ => p.swap)
  · intro p hp
    obtain ⟨h, no⟩ := mem_filter.mp hp
    have ne : p.1 ≠ p.2 := by
      obtain ⟨mem, edge⟩ := mem_filter.mp h
      intro e
      rw [← e, s.norm (mem_product.mp mem).1] at edge
      omega
    have flip := (trichotomous (r := WellOrderingRel) p.1 p.2).resolve_left no
    exact mem_filter.mpr ⟨A.swap_darts _ h, flip.resolve_left ne⟩
  · exact fun _ _ _ _ e => Prod.swap_injective e
  · intro p hp
    obtain ⟨h, yes⟩ := mem_filter.mp hp
    exact ⟨p.swap, mem_filter.mpr ⟨A.swap_darts _ h, asymm (r := WellOrderingRel) yes⟩,
      Prod.swap_swap _⟩
  · exact fun _ _ => rfl

private theorem differences (s : A.Simple u S) (f g : V I → ℤ) :
    (∑ p ∈ A.edges S, (f p.1 - f p.2) * (g p.1 - g p.2)) =
      ∑ x ∈ S, ∑ y ∈ A.nbr S x, f x * (g x - g y) := by
  let F := fun p : V I × V I => f p.1 * (g p.1 - g p.2)
  refine Eq.trans ?_ (A.dart_sum S F)
  rw [split_darts s]
  apply sum_congr rfl
  intro p _
  dsimp only [F, Prod.swap]
  ring

theorem Simple.coordinates [Nonempty I] (s : A.Simple u S) (f g : V I → ℤ) :
    A.B (combine S f) (combine S g) = ∑ p ∈ A.axes S, coordinate f p * coordinate g p := by
  rw [A.symm, A.combine_pair, axes, sum_disjSum, sum_sigma]
  simp only [coordinate, Sum.elim_inl, Sum.elim_inr]
  rw [differences s, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [A.symm, s.local_formula hx (Subset.refl _) g, ite_eq_left hx, ← mul_sum,
    sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub (s.no_branch _ hx)]
  push_cast
  ring

end Data

end ConductorDescent.Interval.Gram
