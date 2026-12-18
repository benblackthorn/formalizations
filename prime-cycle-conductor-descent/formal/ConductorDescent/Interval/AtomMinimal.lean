module

public import ConductorDescent.Interval.Incidence

/-!
# Smallest sets of minimum expansion

For fixed B choose a set T minimizing the increase from T to TB, among
sets with at least two points and at least two points left outside TB.
Among the minimizers choose one of least size. The inverse of the
exterior is another admissible set with no greater increase.
-/

public section

namespace ConductorDescent.Interval.Atom

universe u

open Boundary Finset
open scoped Classical Pointwise

variable {G : Type u} [CommGroup G] [Fintype G] {B S T : Finset G}

/-- Both S and the complement of its product with B contain at least two points. -/
@[expose]
def Admissible (B S : Finset G) : Prop :=
  2 ≤ S.card ∧ (S * B).card + 2 ≤ Fintype.card G

/-- A smallest minimizer, with the equality case included explicitly. -/
structure Minimal (B T : Finset G) : Prop where
  admissible : Admissible B T
  lower : ∀ S, Admissible B S → (T * B).card + S.card ≤ (S * B).card + T.card
  size : ∀ S, Admissible B S → (S * B).card + T.card ≤ (T * B).card + S.card →
    T.card ≤ S.card

theorem smallest (nonempty : B.Nonempty) (good : Admissible B S) :
    ∃ T, Minimal B T := by
  let F := univ.filter (Admissible B)
  let inc := fun X : Finset G => (X * B).card - X.card
  obtain ⟨U, u, hu⟩ := exists_min_image F inc ⟨S, mem_filter.mpr ⟨mem_univ _, good⟩⟩
  obtain ⟨T, t, ht⟩ := exists_min_image (F.filter fun X => inc X = inc U) card
    ⟨U, mem_filter.mpr ⟨u, rfl⟩⟩
  obtain ⟨mem, eq⟩ := mem_filter.mp t
  have low := card_le_card_mul_right (s := T) nonempty
  refine ⟨T, (mem_filter.mp mem).2, fun Y hY => ?_, fun Y hY le => ?_⟩
  · have h := hu Y (mem_filter.mpr ⟨mem_univ _, hY⟩)
    unfold inc at h eq
    have := card_le_card_mul_right (s := Y) nonempty
    omega
  have y : Y ∈ F := mem_filter.mpr ⟨mem_univ _, hY⟩
  apply ht Y
  apply mem_filter.mpr
  refine ⟨y, le_antisymm ?_ (hu Y y)⟩
  unfold inc at eq ⊢
  omega

theorem Minimal.outside (h : Minimal B T) :
    T.card + (T * B).card ≤ Fintype.card G := by
  let U := (T * B)ᶜ⁻¹
  have sub : U * B ⊆ Tᶜ⁻¹ := by
    intro z hz
    obtain ⟨y, hy, b, hb, rfl⟩ := mem_mul.mp hz
    obtain ⟨x, hx, rfl⟩ := mem_inv.mp hy
    apply mem_inv.mpr
    refine ⟨x * b⁻¹, mem_compl.mpr ?_, by simp [mul_comm]⟩
    exact fun h' => mem_compl.mp hx (mem_mul.mpr ⟨_, h', _, hb, inv_mul_cancel_right _ _⟩)
  have upper := card_le_card sub
  have card : U.card = Fintype.card G - (T * B).card := by
    rw [show U = _ from rfl, card_inv, card_compl]
  rw [card_inv, card_compl] at upper
  obtain ⟨low, bound⟩ := h.admissible
  have sz := card_le_univ T
  have := h.size U ⟨by omega, by omega⟩ (by omega)
  omega

end ConductorDescent.Interval.Atom
