module

public import ConductorDescent.Interval.OddSlots
import ConductorDescent.Interval.Normalization

/-!
# Reflecting a two-slot profile

Suppose the rephasing preserves all pooled lags and only the first
row has odd slots, exactly two. Unless their heights are opposite,
the two positions of each colour project to a constant sum. The
resulting reflection is excluded in the endpoint application.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u v w

open Finset
open scoped Classical

namespace Slots

variable {p : ℕ} {G : Type u} [Group G] [Fintype G]
  {J : Type v} [Fintype J] {a b : J → ℤ} {i j : J}
  {Q : Type w} [AddCommGroup Q] (π : G →* Multiplicative Q)
  {A B : Slots p J G}

omit [Fintype G] in
private theorem missing_odd (A : Slots p J G) (a : J → ℤ) {d : ℤ}
    (odd : Odd d) (r : Ratios p J) :
    A.missingSum π a d r =
      ∑ k ∈ oddSites a with a k = d, project π (A.place k (r (some k) none)) := by
  apply sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [mem_filter, mem_univ, true_and, oddSites]
  exact ⟨fun h => ⟨h ▸ odd, h⟩, And.right⟩

omit [Fintype G] in
private theorem trace_pair [DecidableEq J] (empty : (oddSites b).card = 0) (ne : i ≠ j)
    (pair : oddSites a = {i, j}) (avoid : a i ≠ -a j) (z : Phase p) :
    A.trace π a (a i) (fun _ _ => z) + B.trace π b (a i) (fun _ _ => z) =
      project π (A.place i z) +
        if a j = a i then project π (A.place j z) else 0 := by
  obtain ⟨oi, _⟩ := odd_pair pair
  have nz : a i ≠ 0 := by rw [Int.odd_iff] at oi; omega
  have h : a i ≠ -a i := by omega
  have g : a j ≠ -a i := by omega
  rw [trace, trace, missing_odd π A a oi, missing_odd π A a oi.neg,
    missing_odd π B b oi, missing_odd π B b oi.neg]
  simp [card_eq_zero.mp empty, pair, sum_filter, sum_insert, ne, h, g]

theorem colour_sum [DecidableEq J] (pp : p.Prime)
    (pres : PreservesPooledLags (A.letter, B.letter) (A.lift a, B.lift b))
    (empty : (oddSites b).card = 0) (ne : i ≠ j)
    (pair : oddSites a = {i, j}) (avoid : a i ≠ -a j) (z w : Phase p) :
    project π (A.place i z) + project π (A.place j z) =
      project π (A.place i w) + project π (A.place j w) := by
  obtain ⟨oi, oj⟩ := odd_pair pair
  rw [Int.odd_iff] at oi oj
  have e := balanced pp pres π (show a i ≠ 0 by omega) z w
  rw [trace_pair π empty ne pair avoid, trace_pair π empty ne pair avoid] at e
  by_cases eq : a j = a i
  · simpa only [ite_eq_left eq] using e
  have back : oddSites a = {j, i} := pair.trans (pair_comm _ _)
  have other : a j ≠ -a i := by omega
  have f := balanced pp pres π (show a j ≠ 0 by omega) z w
  rw [trace_pair π empty ne.symm back other, trace_pair π empty ne.symm back other] at f
  rw [ite_eq_right eq, ite_eq_right eq, add_zero, add_zero] at e
  rw [ite_eq_right (Ne.symm eq), ite_eq_right (Ne.symm eq), add_zero, add_zero] at f
  rw [e, f]

omit [Fintype J] in
private theorem mirror (hp : 0 < p) (i j : J) (c : Multiplicative Q)
    (sum : ∀ z, π (A.place i z) * π (A.place j z) = c) (y : Multiplicative Q) :
    population π (A.sites (some i)) y = population π (A.sites (some j)) (c / y) := by
  let : Fintype (Phase p) := (Set.finite_of_encard_eq_coe (encard_roots hp)).fintype
  rw [A.population_place, A.population_place]
  apply sum_congr rfl
  intro z _
  have eq : π (A.place i z) = y ↔ π (A.place j z) = c / y := by
    rw [eq_div_iff_mul_eq', ← sum z, mul_comm _ y, mul_left_inj]
    exact eq_comm
  simp only [eq]
  congr 1

theorem reflected [DecidableEq J] (hp : 0 < p) (ne : i ≠ j) (pair : oddSites a = {i, j})
    (sum : ∀ z w, project π (A.place i z) + project π (A.place j z) =
      project π (A.place i w) + project π (A.place j w)) :
    ∃ c, ∀ y, population π (oddSites (A.lift a)) y =
      population π (oddSites (A.lift a)) (c / y) := by
  let w : Phase p := ⟨1, one_pow p⟩
  let c := π (A.place i w) * π (A.place j w)
  have e (z) : π (A.place i z) * π (A.place j z) = c := Multiplicative.toAdd.injective (sum z w)
  have f (z) : π (A.place j z) * π (A.place i z) = c := (mul_comm _ _).trans (e z)
  have part (y) : population π (oddSites (A.lift a)) y =
      population π (A.sites (some i)) y + population π (A.sites (some j)) y := by
    rw [← A.odd_union pair, population, filter_union, card_union_of_disjoint
      ((A.disjoint_slots ne).mono (filter_subset _ _) (filter_subset _ _))]
    rfl
  exact ⟨c, fun y => by
    rw [part, part, mirror π hp i j c e y, mirror π hp j i c f y, add_comm]⟩

end Slots

end ConductorDescent.Interval
