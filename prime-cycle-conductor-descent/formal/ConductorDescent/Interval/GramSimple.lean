module

public import ConductorDescent.Interval.GramCover
import ConductorDescent.Interval.GramDirection

/-!
# Descending to simple roots

Minimize the sum of the positive functional values among finite
generating sets of positive roots. Products one and two would allow
a replacement or deletion, so the surviving products are zero and
minus one.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I]

namespace Data

variable (A : Data I) (u : V I)

/-- Candidate systems of positive roots. -/
@[expose]
def Positive (S : Finset (V I)) : Prop :=
  (∀ x ∈ S, A.B x x = 2 ∧ 0 < A.B u x) ∧ (∀ i, atom i ∈ A.hull S)

/-- Positive generating roots with pairwise nonpositive products. -/
@[expose]
def Simple (S : Finset (V I)) : Prop :=
  A.Positive u S ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → A.B x y = 0 ∨ A.B x y = -1

private theorem least_positive (initial : ∀ i, 0 < A.B u (atom i)) :
    ∃ S : Finset (V I), A.Positive u S ∧
      ∀ T, A.Positive u T → (∑ x ∈ S, (A.B u x).toNat) ≤ ∑ x ∈ T, (A.B u x).toNat := by
  let S : Finset (V I) := univ.image atom
  have init : A.Positive u S := by
    refine ⟨fun x hx => ?_, fun i => A.in_hull (mem_image_of_mem _ (mem_univ i))⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact ⟨A.diag i, initial i⟩
  let cost := fun T : Finset (V I) => ∑ x ∈ T, (A.B u x).toNat
  have exists_cost : ∃ n : ℕ, ∃ T, A.Positive u T ∧ cost T = n := ⟨_, S, init, rfl⟩
  obtain ⟨T, good, eq⟩ := Nat.find_spec exists_cost
  exact ⟨T, good, fun U hu => eq.le.trans (Nat.find_min' exists_cost ⟨U, hu, rfl⟩)⟩

variable {u : V I} {S : Finset (V I)} {x y : V I}

private theorem shorten (pos : A.Positive u S)
    (low : ∀ T, A.Positive u T → (∑ v ∈ S, (A.B u v).toNat) ≤ ∑ v ∈ T, (A.B u v).toNat)
    (hx : x ∈ S) (hy : y ∈ S) (inner : A.B x y = 1)
    (order : A.B u y < A.B u x) : False := by
  have ne : x ≠ y := fun e => order.ne (congrArg (A.B u) e.symm)
  let T := insert (x - y) (S.erase x)
  have posT : A.Positive u T := by
    refine ⟨fun z hz => ?_, A.replace_cover pos.2 hy ne⟩
    rcases mem_insert.mp hz with rfl | h
    · rw [A.norm_sub, (pos.1 _ hx).1, (pos.1 _ hy).1, inner, map_sub]
      omega
    exact pos.1 _ (mem_of_mem_erase h)
  have bound := low _ posT
  have sy := (pos.1 _ hy).2
  rw [← add_sum_erase _ _ hx] at bound
  by_cases dup : x - y ∈ S.erase x
  · rw [show T = _ from insert_eq_of_mem dup] at bound
    omega
  unfold T at bound
  rw [sum_insert dup, map_sub] at bound
  omega

/-- The integral Gram data admit a system of simple roots. -/
theorem simple_roots : ∃ u S, A.Simple u S := by
  obtain ⟨u, initial, reg⟩ := A.direction
  obtain ⟨S, ok, low⟩ := A.least_positive u initial
  refine ⟨u, S, ok, ?_⟩
  intro x hx y hy ne
  obtain ⟨nx, px⟩ := ok.1 _ hx
  obtain ⟨ny, py⟩ := ok.1 _ hy
  have bounds := A.bounds nx ny
  by_cases pos : A.B x y = 1
  · have nz := reg (x - y) (by rw [A.norm_sub, nx, ny, pos]; decide)
    rw [map_sub] at nz
    rcases lt_or_gt_of_ne (sub_ne_zero.mp nz) with h | h
    · exact (A.shorten ok low hy hx ((A.symm _ _).trans pos) h).elim
    exact (A.shorten ok low hx hy pos h).elim
  by_cases dup : A.B x y = 2
  · have eq := A.radical (x := x - y) (by rw [A.norm_sub, nx, ny, dup]; decide)
    have bound := low (S.erase x) ⟨fun z hz => ok.1 z (mem_of_mem_erase hz),
      A.erase_cover ok.2 hy ne eq⟩
    rw [← add_sum_erase _ _ hx] at bound
    omega
  by_cases neg : A.B x y = -2
  · have eq := A.radical (x := x + y) (by rw [A.norm_add, nx, ny, neg]; decide)
    have zero : A.B u (x + y) = 0 := by rw [A.symm, eq, LinearMap.zero_apply]
    rw [map_add] at zero
    omega
  omega

end Data

end ConductorDescent.Interval.Gram
