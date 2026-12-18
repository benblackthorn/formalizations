module

public import ConductorDescent.Census24.OddAlignment
import ConductorDescent.Census24.OddRepresentatives
public import ConductorDescent.Census24.OddLinear

/-!
# The first moments exclude all seven exceptions
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

theorem seven {q : ℕ} [Fact q.Prime] (hq : q ∣ Linear.base) : Seven q := by
  have hs : ∀ i : Fin 34, exceptional i = true →
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 24 := by decide
  intro i h
  rcases hs i h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Linear.exact0 hq
  · exact Linear.exact1 hq
  · exact Linear.exact2 hq
  · exact Linear.exact3 hq
  · exact Linear.exact4 hq
  · exact Linear.exact5 hq
  · exact Linear.exact24 hq

theorem Trial.profile {q : ℕ} [Fact q.Prime] {xs ys : Slots q}
    (h : Trial xs ys) (hq : q.Coprime 5) (hd : q ∣ Linear.base) (hc : BaseBound) :
    ∃ u v : Word q, Complete u ∧ Complete v ∧ Pooled u v ∧ Listed u xs ∧ Listed v ys ∧
      Profile (reduce q ∘ u) ∧ Profile (reduce q ∘ v) :=
  h.aligned hq hc (seven hd)

end ConductorDescent.Census24.OddLabels
