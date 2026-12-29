module

public import RFT41C14SixProducts

public section

/- Original ordered mixed strips 6×6,6×7,6×8. Only 6×6 has distinct profile transposes inside
the strip. No exceptional rank data are needed for the partition. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

private theorem combine {A B : Prop} [Decidable A] [Decidable B]
    (z : ℤ) (no : A → B → False) :
    (if A then z else 0)+(if B then z else 0) =
      (if A ∨ B then z else 0) := by
  by_cases a : A
  · have b : ¬B := no a
    simp [a,b]
  · simp [a]

private theorem layout (hq : IsPrimitiveRoot q 14) (U V : Side) (t : ℕ)
    (P : Prop) [Decidable P]
    (range : P → U.card=6 ∧ V.card=t ∧ 0<small U ∧ 0<small V)
    (hits : U.card=6 → V.card=t → 0<small U → 0<small V →
      large U>large V ∨ small U>small V → P) :
    mixedCell q 6 t (U,V) = if P then loss q U V else 0 := by
  simp only [mixedCell,Seven.mixed_iff,loss]
  have u := balancedWidths U
  have lo := sorted_rank hq U V
  change min (large U) (large V)+min (small U) (small V) ≤ actual q (U,V) at lo
  by_cases p : P
  · rw [ite_eq_left (range p),ite_eq_left p]
  rw [ite_eq_right p]
  by_cases g : U.card=6 ∧ V.card=t ∧ 0<small U ∧ 0<small V
  · rw [ite_eq_left g]
    obtain ⟨a,b,c,d⟩ := g
    have no := fun w => p (hits a b c d w)
    have lg : large U ≤ large V := le_of_not_gt fun h => no (Or.inl h)
    have sm : small U ≤ small V := le_of_not_gt fun h => no (Or.inr h)
    rw [min_eq_left lg, min_eq_left sm, u.1] at lo
    exact_mod_cast Nat.sub_eq_zero_of_le (le_trans (min_le_left U.card V.card) lo)
  · rw [ite_eq_right g]

private theorem split_6 (hq : IsPrimitiveRoot q 14) (U V : Side) :
    mixedCell q 6 6 (U,V) =
      fixed q 4 2 5 1 U V +
      fixed q 3 3 5 1 U V +
      fixed q 3 3 4 2 U V +
      fixed q 5 1 4 2 U V +
      fixed q 5 1 3 3 U V +
      fixed q 4 2 3 3 U V := by
  have u := balancedWidths U
  have v := balancedWidths V
  unfold fixed
  rw [combine]
  case no => unfold shape; omega
  rw [combine]
  case no => unfold shape; omega
  rw [combine]
  case no => unfold shape; omega
  rw [combine]
  case no => unfold shape; omega
  rw [combine]
  case no => unfold shape; omega
  apply layout hq
  · unfold shape
    omega
  · unfold shape
    omega

theorem mixed_6 (hq : IsPrimitiveRoot q 14) :
    mixed q 6 6=2*(
      block q 4 2 5 1+block q 3 3 5 1+block q 3 3 4 2) := by
  calc
    _ = ∑ p : Masks, (
          fixed q 4 2 5 1 p.1 p.2 +
          fixed q 3 3 5 1 p.1 p.2 +
          fixed q 3 3 4 2 p.1 p.2 +
          fixed q 5 1 4 2 p.1 p.2 +
          fixed q 5 1 3 3 p.1 p.2 +
          fixed q 4 2 3 3 p.1 p.2) := by
        refine Finset.sum_congr rfl ?_
        rintro ⟨U,V⟩ _
        exact split_6 hq U V
    _ = _ := by
      rw [Finset.sum_add_distrib,
        Finset.sum_add_distrib,
        Finset.sum_add_distrib,
        Finset.sum_add_distrib,
        Finset.sum_add_distrib]
      change block q 4 2 5 1+
        block q 3 3 5 1+
        block q 3 3 4 2+
        block q 5 1 4 2+
        block q 5 1 3 3+
        block q 4 2 3 3=_
      rw [block_reverse q 4 2 5 1,block_reverse q 3 3 5 1,block_reverse q 3 3 4 2]
      ring

private theorem split_7 (hq : IsPrimitiveRoot q 14) (U V : Side) :
    mixedCell q 6 7 (U,V) =
      fixed q 4 2 6 1 U V +
      fixed q 3 3 6 1 U V +
      fixed q 3 3 5 2 U V +
      fixed q 5 1 4 3 U V := by
  have u := balancedWidths U
  have v := balancedWidths V
  unfold fixed
  rw [combine]
  case no => unfold shape; omega
  rw [combine]
  case no => unfold shape; omega
  rw [combine]
  case no => unfold shape; omega
  apply layout hq
  · unfold shape
    omega
  · unfold shape
    omega

theorem mixed_7 (hq : IsPrimitiveRoot q 14) :
    mixed q 6 7=
      block q 4 2 6 1+block q 3 3 6 1+block q 3 3 5 2+block q 5 1 4 3 := by
  calc
    _ = ∑ p : Masks, (
          fixed q 4 2 6 1 p.1 p.2 +
          fixed q 3 3 6 1 p.1 p.2 +
          fixed q 3 3 5 2 p.1 p.2 +
          fixed q 5 1 4 3 p.1 p.2) := by
        refine Finset.sum_congr rfl ?_
        rintro ⟨U,V⟩ _
        exact split_7 hq U V
    _ = _ := by
      rw [Finset.sum_add_distrib,
        Finset.sum_add_distrib,
        Finset.sum_add_distrib]; rfl

private theorem split_8 (hq : IsPrimitiveRoot q 14) (U V : Side) :
    mixedCell q 6 8 (U,V) =
      fixed q 4 2 7 1 U V +
      fixed q 3 3 7 1 U V +
      fixed q 3 3 6 2 U V +
      fixed q 5 1 4 4 U V := by
  have u := balancedWidths U
  have v := balancedWidths V
  unfold fixed
  rw [combine]
  case no => unfold shape; omega
  rw [combine]
  case no => unfold shape; omega
  rw [combine]
  case no => unfold shape; omega
  apply layout hq
  · unfold shape
    omega
  · unfold shape
    omega

theorem mixed_8 (hq : IsPrimitiveRoot q 14) :
    mixed q 6 8=
      block q 4 2 7 1+block q 3 3 7 1+block q 3 3 6 2+block q 5 1 4 4 := by
  calc
    _ = ∑ p : Masks, (
          fixed q 4 2 7 1 p.1 p.2 +
          fixed q 3 3 7 1 p.1 p.2 +
          fixed q 3 3 6 2 p.1 p.2 +
          fixed q 5 1 4 4 p.1 p.2) := by
        refine Finset.sum_congr rfl ?_
        rintro ⟨U,V⟩ _
        exact split_8 hq U V
    _ = _ := by
      rw [Finset.sum_add_distrib,
        Finset.sum_add_distrib,
        Finset.sum_add_distrib]; rfl

end RF.T41.Fourteen.Rows.SixTally
