module

public import Order25OrbitStabilizer
public import Order25OrbitMoveWord
import Order25OrbitStabilizerActor

public section

/- Solution-side descent along the original ordinary relation.
   Reads is a pullback, so the permutation on the new row labels is
   m.rows⁻¹ ∘ p.rows ∘ m.rows. No atlas, tally or selected decoder. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer
open TransposeJoin

variable {A B : Table} {m p : Move}

/-- Conjugate a symmetry by an equivalence, using the inverse permutation on the outside. -/
def transportActor (m p : Move) : Move := chain (chain (back m) p) m

theorem transport_reads (edge : Reads m A B) (self : Reads p A A) :
    Reads (transportActor m p) B B :=
  chained (chained (reversed edge) self) edge

theorem transport_cols (m : Move) (fixed : p.cols = Equiv.refl Site) :
    (transportActor m p).cols = Equiv.refl Site := by
  apply Equiv.ext
  intro j
  change m.cols.symm (p.cols (m.cols j)) = j
  rw [fixed]
  exact m.cols.symm_apply_apply j

theorem transport_row (m p : Move) (a : Site) :
    m.rows ((transportActor m p).rows a) = p.rows (m.rows a) :=
  m.rows.apply_symm_apply (p.rows (m.rows a))

theorem moves_anchor (m p : Move) (a : Site) :
    (transportActor m p).rows a ≠ a ↔ p.rows (m.rows a) ≠ m.rows a := by
  constructor
  · intro h eq
    exact h (m.rows.injective ((transport_row m p a).trans eq))
  · intro h eq
    exact h ((transport_row m p a).symm.trans (congrArg m.rows eq))

/-- A symmetry fixes the column labels and sends row a to a different row. -/
def MovesBase (A : Table) (a : Site) : Prop :=
  ∃ p : Move, Reads p A A ∧ p.cols = Equiv.refl Site ∧ p.rows a ≠ a

theorem carry_base (edge : Reads m A B) (a : Site) :
    MovesBase A (m.rows a) → MovesBase B a := by
  intro h
  obtain ⟨p,self,fixed,ne⟩ := h
  exact ⟨transportActor m p, transport_reads edge self, transport_cols m fixed,
    (moves_anchor m p a).mpr ne⟩

/-- No distinctness is needed for the two literal self-move predicates. -/
theorem moves_iff (edge : Reads m A B) (a : Site) :
    MovesBase A (m.rows a) ↔ MovesBase B a := by
  refine ⟨carry_base edge a, ?_⟩
  intro h
  apply carry_base (reversed edge) (m.rows a)
  change MovesBase B (m.rows.symm (m.rows a))
  rw [Equiv.symm_apply_apply]
  exact h

/-- A target constant difference pulls back to a source constant
    difference. Thus the second table needs no separate Gram premise. -/
theorem carry_sep (edge : Reads m A B)
    (sep : Function.Injective (fun i => cls (A i))) :
    Function.Injective (fun i => cls (B i)) := by
  intro i k same
  have shift : ∃ t : Five, ∀ j, B i j = B k j + t := Quotient.exact same
  obtain ⟨t, ht⟩ := shift
  apply m.rows.injective
  apply sep
  apply Quotient.sound
  refine ⟨m.f k + t - m.f i, ?_⟩
  intro j
  calc
    A (m.rows i) j = B i (m.cols.symm j) - m.f i - m.g (m.cols.symm j) := by
      rw [edge i (m.cols.symm j), Equiv.apply_symm_apply]
      ring
    _ = _ := by
      rw [ht (m.cols.symm j), edge k (m.cols.symm j), Equiv.apply_symm_apply]
      ring

/-- Supply sep at the source only (for instance by gram_separates).
    This is descent under Ordinary, not under its transpose extension. -/
theorem ordinary_translation (edge : Ordinary A B)
    (sep : Function.Injective (fun i => cls (A i))) :
    HasTranslation A ↔ HasTranslation B := by
  obtain ⟨m,h⟩ := edge
  let a : Site := (0,0)
  rw [actor_iff A (m.rows a) sep, actor_iff B a (carry_sep h sep)]
  exact moves_iff h a

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer
