module

public import ConductorDescent.Interval.MotionVanish
import ConductorDescent.Interval.Test

/-!
# A base point over the prime alphabet

Remove the prescribed rotations and record every integral motion
compatible with the original comparisons. The same slot partitions
work for every such motion.
-/

public section

namespace ConductorDescent.Interval.Motion

universe u v

open Boundary Finset Labels
open scoped Classical

variable {k p j : ℕ} {G : Type u} [Group G] [Fintype G]
  {W V : G → ℂ} {S T : Slots p (Fin 3) G}

/-- Site heights induced on both rows by a vector on the six slots. -/
@[expose]
def heights (S T : Slots p (Fin 3) G) (z : Place → ℤ) : SiteHeights G :=
  (S.lift (z ∘ Sum.inl), T.lift (z ∘ Sum.inr))

/-- A starting pair on which all the comparison vectors work. -/
structure Starting (S T : Slots p (Fin 3) G) (x : Place → Label k) : Prop where
  member : (S.letter, T.letter) ∈ normalizedPairs p G
  moves : ∀ z, Fits x z → PreservesPooledLags (S.letter, T.letter) (heights S T z)

omit [Group G] in
private theorem normalized (hp : 1 < p) (S : Slots p (Fin 3) G) :
    rowSum S.letter = -1 := by
  simpa using Interval.cycle_sum hp (S.lifting 0) 1

theorem starting (A : Marked k p (Fin 3) W) (B : Marked k p (Fin 3) V)
    (hp : 1 < p) (l : IsRow k W) (r : IsRow k V)
    (cyc : ∀ t : G, t ≠ 1 → SplitsIntoCycles j p (correctedList W V t))
    {u : Place → Label k} (fits : Fits (pair A.code B.code) u)
    (lift : ∀ i, p • u i = pair A.code B.code i) :
    ∃ S T : Slots p (Fin 3) G, Starting S T (pair A.code B.code) ∧
      (∀ x, W x = S.letter x * value ((S.slot x).elim 0 (u ∘ Sum.inl))) ∧
      (∀ x, V x = T.letter x * value ((T.slot x).elim 0 (u ∘ Sum.inr))) := by
  obtain ⟨S, a, first⟩ := base hp.ne_zero A (u ∘ Sum.inl) (fun i => lift (.inl i))
  obtain ⟨T, b, second⟩ := base hp.ne_zero B (u ∘ Sum.inr) (fun i => lift (.inr i))
  have all (t : G) (ne : t ≠ 1) {y : Place → ℤ} (move : Fits (pair A.code B.code) y) :=
    lag_zero hp (cyc t ne) (old A B S T l r a b t) fits
      (rotated S T hp.ne_zero A.hk u l r first second t) move
  have trivial : Fits (pair A.code B.code) (0 : Place → ℤ) := by
    have e (i) : edge (0 : Place → ℤ) i = 0 := by
      rcases i with ⟨i, j⟩ | ⟨i, j⟩ <;> cases i <;> cases j <;> simp [edge, gap]
    exact fun i j _ => (e i).trans (e j).symm
  have start (t : G) (ne : t ≠ 1) :
      autocorrelation S.letter t + autocorrelation T.letter t = -2 := by
    simpa [rephase] using all t ne trivial 1 norm_one
  refine ⟨S, T, ⟨⟨⟨S.alphabet, T.alphabet, start⟩, normalized hp S, normalized hp T⟩, ?_⟩,
    first, second⟩
  intro z ok w hw t
  by_cases ne : t = 1
  · subst t
    exact congrArg₂ (· + ·) (lag_one S.letter _ hw) (lag_one T.letter _ hw)
  exact (all t ne ok w hw).trans (start t ne).symm

end ConductorDescent.Interval.Motion
