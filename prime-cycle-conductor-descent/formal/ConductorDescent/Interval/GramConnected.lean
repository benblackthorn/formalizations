module

public import ConductorDescent.Interval.GramMass

/-!
# Connectedness of the simple-root diagram

An orthogonal partition of the simple roots splits every integral
combination into two even-norm terms. For each original generator
at least one term is therefore radical. Connectedness propagates
the same choice across all the original generators.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I]

namespace Data

variable {A : Data I} {u : V I} {S T U : Finset (V I)} {x : V I}

private theorem against_part (zero : ∀ y ∈ T, A.B x y = 0) (f : V I → ℤ) :
    A.B x (combine T f) = 0 := by
  rw [A.combine_pair]
  exact sum_eq_zero fun y hy => by rw [zero _ hy, mul_zero]

private theorem cross_zero (zero : ∀ x ∈ T, ∀ y ∈ U, A.B x y = 0)
    (f g : V I → ℤ) : A.B (combine T f) (combine U g) = 0 := by
  rw [A.symm, A.combine_pair]
  exact sum_eq_zero fun x hx => by rw [A.symm, against_part (zero _ hx), mul_zero]

private theorem seen (A : Data I) (nx : A.B x x = 2) : ∃ i, A.B x (atom i) ≠ 0 := by
  by_contra! zero
  have eq : A.B x x = 0 := by
    calc
      _ = A.B x (∑ i, x i • atom i) := congrArg (A.B x) (decompose x).symm
      _ = 0 := by simp only [map_sum, map_smul, zero, smul_zero, sum_const_zero]
  omega

private theorem one_side (s : A.Simple u S) (st : T ⊆ S) (su : U ⊆ S)
    (zero : ∀ x ∈ T, ∀ y ∈ U, A.B x y = 0) (f : V I → ℤ)
    (norm : A.B (combine T f + combine U f) (combine T f + combine U f) = 2) :
    A.B (combine T f) = 0 ∨ A.B (combine U f) = 0 := by
  rw [A.norm_add, cross_zero zero] at norm
  have left := A.pos (combine T f)
  have right := A.pos (combine U f)
  obtain ⟨i, hi⟩ := s.even st f
  obtain ⟨j, hj⟩ := s.even su f
  rcases show A.B (combine T f) (combine T f) = 0 ∨
      A.B (combine U f) (combine U f) = 0 by omega with l | r
  · exact .inl (A.radical l)
  · exact .inr (A.radical r)

/-- No orthogonal partition of the simple roots into two nonempty pieces. -/
theorem Simple.connected (s : A.Simple u S) (dis : Disjoint T U) (cover : T ∪ U = S)
    (nt : T.Nonempty) (nu : U.Nonempty) (zero : ∀ x ∈ T, ∀ y ∈ U, A.B x y = 0) : False := by
  have st : T ⊆ S := cover ▸ subset_union_left
  have su : U ⊆ S := cover ▸ subset_union_right
  obtain ⟨f, eq⟩ := A.coefficients s.1.2
  let a := fun i => combine T (f i)
  let b := fun i => combine U (f i)
  have both (i) : A.B (a i + b i) = A.B (atom i) := by
    rw [← eq, ← cover, combine_union dis]
  have side (i) : A.B (a i) = 0 ∨ A.B (b i) = 0 :=
    one_side s st su zero (f i) ((A.aligned (both i) (both i)).trans (A.diag i))
  have left (i) (h : A.B (b i) = 0) : A.B (a i) = A.B (atom i) := by
    simpa only [map_add, h, add_zero] using both i
  have right (i) (h : A.B (a i) = 0) : A.B (b i) = A.B (atom i) := by
    simpa only [map_add, h, zero_add] using both i
  have seed : ∃ i, A.B (b i) = 0 := by
    obtain ⟨x, hx⟩ := nt
    obtain ⟨i, hi⟩ := A.seen (s.norm (st hx))
    refine ⟨i, (side i).resolve_left fun h => hi ?_⟩
    exact (A.transfer (right i h).symm _).trans (against_part (zero _ hx) _)
  have all := A.conn (fun i => A.B (b i) = 0) seed (by
    intro i j h edge
    refine (side j).resolve_left fun g => edge ?_
    exact (A.aligned (left i h).symm (right j g).symm).trans (cross_zero zero _ _))
  obtain ⟨y, hy⟩ := nu
  obtain ⟨i, hi⟩ := A.seen (s.norm (su hy))
  exact hi ((A.transfer (left i (all i)).symm _).trans
    (against_part (fun x hx => (A.symm _ _).trans (zero x hx _ hy)) _))

end Data

end ConductorDescent.Interval.Gram
