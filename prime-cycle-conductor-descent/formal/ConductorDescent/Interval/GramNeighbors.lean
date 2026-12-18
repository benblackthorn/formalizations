module

public import ConductorDescent.Interval.GramConnected

/-!
# Local pairing formulas for simple roots

Each vertex contributes a diagonal coefficient two, with one
subtraction per neighbour. The same identity applies on any
subset, omitting the diagonal when the vertex is outside it.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I]

namespace Data

variable {A : Data I} {u : V I} {S T U : Finset (V I)} {x y : V I}

/-- Neighbours in a specified part of the simple-root diagram. -/
@[expose]
noncomputable def nbr (A : Data I) (T : Finset (V I)) (x : V I) : Finset (V I) :=
  T.filter fun y => A.B x y = -1

theorem mem_nbr : y ∈ A.nbr T x ↔ y ∈ T ∧ A.B x y = -1 := mem_filter

theorem nbr_subset (A : Data I) (T : Finset (V I)) (x : V I) : A.nbr T x ⊆ T :=
  filter_subset _ _

theorem nbr_mono (A : Data I) (sub : T ⊆ S) (x : V I) : A.nbr T x ⊆ A.nbr S x :=
  filter_subset_filter _ sub

theorem nbr_union (A : Data I) (dis : Disjoint T U) (x : V I) :
    (A.nbr (T ∪ U) x).card = (A.nbr T x).card + (A.nbr U x).card := by
  rw [nbr, filter_union]
  exact card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))

theorem Simple.entry (s : A.Simple u S) (hx : x ∈ S) (hy : y ∈ S) :
    A.B x y = (if y = x then 2 else 0) - if A.B x y = -1 then 1 else 0 := by
  by_cases h : y = x
  · subst y
    simp [s.norm hx]
  have off := s.edge hx hy (Ne.symm h)
  split_ifs <;> omega

theorem Simple.local_formula (s : A.Simple u S) (hx : x ∈ S)
    (sub : T ⊆ S) (c : V I → ℤ) :
    A.B x (combine T c) = (if x ∈ T then 2 * c x else 0) - ∑ y ∈ A.nbr T x, c y := by
  have eq (y : V I) (hy : y ∈ T) :
      c y * A.B x y =
        (if y = x then 2 * c y else 0) - (if A.B x y = -1 then c y else 0) := by
    conv_lhs => rw [s.entry hx (sub hy)]
    split_ifs <;> omega
  rw [A.combine_pair, sum_congr rfl eq, sum_sub_distrib, sum_ite_eq', nbr, sum_filter]

theorem Simple.local_mass (s : A.Simple u S) (hx : x ∈ S) (sub : T ⊆ S) :
    A.B x (mass T) = (if x ∈ T then 2 else 0) - (A.nbr T x).card := by
  simpa only [combine, one_smul, mass, mul_one, sum_const, nsmul_eq_mul] using
    s.local_formula hx sub (fun _ => 1)

theorem Simple.inside (s : A.Simple u S) (hx : x ∈ S) (sub : T ⊆ S) (mem : x ∈ T) :
    A.B x (mass T) = 2 - (A.nbr T x).card := by
  rw [s.local_mass hx sub, ite_eq_left mem]

theorem Simple.outside (s : A.Simple u S) (hx : x ∈ S) (sub : T ⊆ S) (out : x ∉ T) :
    A.B x (mass T) = -(A.nbr T x).card := by
  rw [s.local_mass hx sub, ite_eq_right out, zero_sub]

theorem Simple.no_loop (s : A.Simple u S) (hx : x ∈ S) : x ∉ A.nbr T x := by
  simp only [mem_nbr, s.norm hx]
  omega

end Data

end ConductorDescent.Interval.Gram
