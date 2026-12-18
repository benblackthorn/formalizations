module

public import ConductorDescent.Interval.FifteenProjection
import ConductorDescent.Interval.ClassMoves
import ConductorDescent.Interval.TernaryRows

/-!
# Aligning lifts with the two ternary representatives

Undo the two origins and orientations before examining the labels.
All these moves, including a possible exchange, stay in the normalized
class of the original pair.
-/

public section

namespace ConductorDescent.Interval.Fifteen

open Mixed ClassMoves

private theorem undo (i : Placement) (W : Row) : ∃ j, place j (place i W) = W := by
  rcases i with ⟨b, u⟩
  let t : CyclicTime 8 := Multiplicative.ofAdd u
  have neg : Multiplicative.ofAdd (α := ZMod 8) (-u) = t⁻¹ := rfl
  cases b
  · refine ⟨(false, -u), ?_⟩
    funext x
    simp [place, neg, t]
  · refine ⟨(true, u), ?_⟩
    funext x
    simp [place, adjoint, mul_comm]

private theorem remove_placements {k : ℕ} (hk : 0 < k)
    (P : ↥(normalizedPairs k (CyclicTime 8))) (i j : Placement) (A B : Row)
    (e : (place i A, place j B) = projectAtEight k P.val) :
    ∃ Q ∈ cyclicClass k P, projectAtEight k Q = (A, B) := by
  obtain ⟨u, hu⟩ := undo i A
  obtain ⟨v, hv⟩ := undo j B
  have l : primaryProjection k 3 ∘ P.val.1 = place i A := congrArg Prod.fst e.symm
  have r : primaryProjection k 3 ∘ P.val.2 = place j B := congrArg Prod.snd e.symm
  have eq (a : Placement) (W : Row) :
      primaryProjection k 3 ∘ place a W = place a (primaryProjection k 3 ∘ W) :=
    place_power a W _
  refine ⟨_, place_both hk (self P) u v, ?_⟩
  simp only [projectAtEight, eq, l, r, hu, hv]

private theorem orientation {ω : ℂ} (h : IsPrimitiveRoot ω 3) (i : Placement) :
    place i (Ternary.row ω Ternary.repeated) =
    Ternary.place ω Ternary.repeated Ternary.reversed i.1 i.2 := by
  rcases i with ⟨a, t⟩
  cases a
  · rfl
  · change _ = fun x => Ternary.row ω Ternary.reversed
      (x * Multiplicative.ofAdd (α := ZMod 8) t)
    rw [Ternary.adjoint_repeated h]
    rfl

open Ternary in
/-- A normalized fifteenth-root pair on `C₈` has a representative
lying over one of the two unshifted ternary pairs. -/
theorem align {ξ : ℂ} (h : IsPrimitiveRoot ξ 15) (P : ↥(normalizedPairs 15 (CyclicTime 8))) :
    ∃ Q ∈ cyclicClass 15 P,
      projectAtEight 15 Q = (row (ξ ^ 5) first, row (ξ ^ 5) second) ∨
      projectAtEight 15 Q = (row (ξ ^ 5) repeated, row (ξ ^ 5) repeated) := by
  have hp : IsPrimitiveRoot (ξ ^ 5) 3 := h.pow (by decide) rfl
  rcases project_classes h P.property with ⟨⟨b, u, v⟩, eq⟩ | ⟨⟨i, j⟩, eq⟩
  · obtain ⟨Q, hq, hit⟩ := remove_placements (by decide) P (false, u) (false, v)
      (row (ξ ^ 5) (if b then second else first))
      (row (ξ ^ 5) (if !b then second else first)) eq
    cases b
    · exact ⟨Q, hq, .inl hit⟩
    · have step : CyclicMove 15 Q Q.swap := .inr (.inr (.inr (.inl rfl)))
      exact ⟨Q.swap, advance (by decide) (by decide) hq step, .inl (congrArg Prod.swap hit)⟩
  · obtain ⟨Q, hq, hit⟩ := remove_placements (by decide) P i j
      (row (ξ ^ 5) repeated) (row (ξ ^ 5) repeated)
      ((congrArg₂ Prod.mk (orientation hp i) (orientation hp j)).trans eq)
    exact ⟨Q, hq, .inr hit⟩

end ConductorDescent.Interval.Fifteen
