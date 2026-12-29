module

public import Cyc22EraseFourAlternant

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

variable {R : Type*} [CommRing R]

/-- Sum of the four coordinatewise outer products at a fixed second index. -/
@[expose] def mix (f g : Key → Vec R) (r s t u k : Key) : Vec R :=
  fun i => f r i * g r k + (f s i * g s k + (f t i * g t k + f u i * g u k))

/-- Contraction over the six pairs of a four-element slice. -/
@[expose] def pairs (A D : Key → Key → R) (r s t u : Key) : R :=
  A r s * D r s + A r t * D r t + A r u * D r u +
  A s t * D s t + A s u * D s u + A t u * D t u

/-- Contraction over the four triples of a four-element slice. -/
@[expose] def triples (A D : Key → Key → Key → R) (r s t u : Key) : R :=
  A r s t * D r s t + A r s u * D r s u + A r t u * D r t u + A s t u * D s t u

/-- Two-coordinate wedge applied to a selected pair of vectors. -/
@[expose] def pairsOf (j l : Key) (f : Key → Vec R) (x y : Key) := wedge j l (f x) (f y)
/-- Three-coordinate bracket applied to a selected triple of vectors. -/
@[expose] def triplesOf (j l c : Key) (f : Key → Vec R) (x y z : Key) :=
  bracket j l c (f x) (f y) (f z)

theorem pairs_mix (f g : Key → Vec R) (r s t u j l b e : Key) :
    wedge j l (mix f g r s t u b) (mix f g r s t u e) =
      pairs (pairsOf j l f) (pairsOf b e g) r s t u := by
  unfold pairs pairsOf wedge minorTwo mix
  ring

theorem laplace (j l c : Key) (x y z : Vec R) :
    bracket j l c x y z =
    x j * wedge l c y z - x l * wedge j c y z + x c * wedge j l y z := by
  unfold bracket cubic wedge minorTwo
  ring

theorem expand_two (f g : Key → Vec R) (r s t u j l c e k : Key) (h : Vec R) :
    bracket j l c h (mix f g r s t u e) (mix f g r s t u k) =
    pairs (fun x y => bracket j l c h (f x) (f y)) (pairsOf e k g) r s t u := by
  rw [laplace, pairs_mix, pairs_mix, pairs_mix]
  simp only [pairs, laplace]
  unfold pairsOf
  ring

/-- Expand only the first column. All six cofactor positions retain
their signs, including the two nonadjacent pairs. -/
theorem signed_pairs (f g : Key → Vec R) (r s t u j l c b : Key) :
    let D := triplesOf j l c f
    let T := fun x y => bracket j l c (mix f g r s t u b) (f x) (f y)
    T r s = g t b * D r s t + g u b * D r s u ∧
    T r t = -g s b * D r s t + g u b * D r t u ∧
    T r u = -g s b * D r s u - g t b * D r t u ∧
    T s t = g r b * D r s t + g u b * D s t u ∧
    T s u = g r b * D r s u - g t b * D s t u ∧
    T t u = g r b * D r t u + g s b * D s t u := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> unfold triplesOf bracket cubic mix <;> ring

theorem triples_laplace (g : Key → Vec R) (b e k r s t : Key) :
    triplesOf b e k g r s t =
      g r b * pairsOf e k g s t - g s b * pairsOf e k g r t + g t b * pairsOf e k g r s := by
  unfold triplesOf pairsOf bracket wedge cubic minorTwo
  ring

theorem triples_mix (f g : Key → Vec R) (r s t u j l c b e k : Key) :
    bracket j l c (mix f g r s t u b) (mix f g r s t u e) (mix f g r s t u k) =
      triples (triplesOf j l c f) (triplesOf b e k g) r s t u := by
  obtain ⟨rs,rt,ru,st,su,tu⟩ := signed_pairs f g r s t u j l c b
  rw [expand_two]
  simp only [pairs,rs,rt,ru,st,su,tu,triples,triples_laplace g]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
