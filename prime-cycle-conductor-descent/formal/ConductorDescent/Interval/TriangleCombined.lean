module

import ConductorDescent.Interval.TriangleComparison
public import ConductorDescent.Interval.TriangleTotals
import ConductorDescent.Interval.SevenCycles

/-!
# Balance at every nonidentity lag

The comparison of the three internal counts is a weak inequality
at each lag. Its sum over all seven nonidentity lags is an equality.
The product of the entries then resolves the pentagons into triangles.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary

open scoped Classical

universe w

variable {G : Type w} [Group G] [Fintype G]
variable {k : ℕ} {X : Multiset ℂ}

private theorem compare_list (ko : Odd k) (least : 3 = k.minFac)
    (none7 : ∀ u ∈ roots k, ∀ Z, Cycles k Z → X = cycleBag 7 u + Z → False)
    (supp : Support X) (size : X.card = 18) (twice : 2 ≤ X.count 1)
    (prod : X.prod = 1) (cyc : Cycles k X) :
    primitive X ≤ 2 * X.count 1 ∧ (primitive X = 2 * X.count 1 → Balanced X) := by
  rcases alternatives ko least none7 supp size twice cyc with
    bal | ⟨a, ha, b, hb, c, hc, d, hd, eq⟩
  · exact ⟨bal.primitive_eq.le, fun _ => bal⟩
  let Y := cycleBag 5 b + cycleBag 5 c + cycleBag 5 d
  change X = cycleBag 3 a + Y at eq
  have nz := letter_ne_zero ko.pos.ne' ha
  have left := balanced_triangle nz
  have hit : 1 ≤ Y.count 1 := by
    rw [eq, Multiset.count_add, cycle_multiplicity (by decide) nz] at twice
    split at twice <;> omega
  have l : cycleBag 5 b ≤ X := le_self_add.trans (le_self_add.trans (by rw [eq]; exact le_add_self))
  have m : cycleBag 5 c ≤ X := le_add_self.trans (le_self_add.trans (by rw [eq]; exact le_add_self))
  have r : cycleBag 5 d ≤ X := le_add_self.trans (by rw [eq]; exact le_add_self)
  have base : ∃ e ∈ roots k, e ^ 5 = 1 ∧ cycleBag 5 e ≤ X := by
    have mem : (1 : ℂ) ∈ Y := Multiset.count_pos.mp hit
    simp only [Y, Multiset.mem_add] at mem
    have power {e : ℂ} (h : 1 ∈ cycleBag 5 e) :
        e ^ 5 = 1 := (cycle_power (by decide) h).symm.trans (one_pow _)
    rcases mem with (b' | c') | d'
    · exact ⟨b, hb, power b', l⟩
    · exact ⟨c, hc, power c', m⟩
    · exact ⟨d, hd, power d', r⟩
  obtain ⟨e, he, e5, sub⟩ := base
  have all {v : ℂ} (hv : v ∈ roots k) (h : cycleBag 5 v ≤ X) : (v ^ 5) ^ 3 = 1 :=
    supp.fifths_in_base ko he hv e5 sub h
  obtain ⟨bound, good⟩ := compare_pentagons (letter_ne_zero ko.pos.ne' hb)
    (letter_ne_zero ko.pos.ne' hc) (letter_ne_zero ko.pos.ne' hd)
    (all hb l) (all hc m) (all hd r) (X := Y) rfl hit
  rw [eq, primitive_add, Multiset.count_add, left.primitive_eq]
  refine ⟨by omega, fun h => ?_⟩
  obtain ⟨one, finish⟩ := good (by omega)
  have a3 : a ^ 3 = 1 := by
    rw [eq, Multiset.count_add, one, cycle_multiplicity (by decide) nz, one_pow] at twice
    split at twice <;> first | omega | exact Eq.symm ‹_›
  rw [eq, Multiset.prod_add, triangle_product, a3, one_mul] at prod
  exact left.add (finish prod)

theorem all_balanced (ko : Odd k) (dv : 3 ∣ k) (n : Fintype.card G = 8)
    {P : (G → ℂ) × (G → ℂ)} (hp : P ∈ normalizedPairs k G)
    (cyc : ∀ t, t ≠ 1 → Cycles k (rowBag (correctedList P.1 P.2 t))) :
    ∀ t, t ≠ 1 → Balanced (rowBag (correctedList P.1 P.2 t)) := by
  obtain ⟨S, bound, all⟩ := restricted_support ko dv n hp
  let F := fun t => rowBag (correctedList P.1 P.2 t)
  let I := Finset.univ.erase (1 : G)
  have each (t) (ht : t ∈ I) :
      primitive (F t) ≤ 2 * (F t).count 1 ∧
      (primitive (F t) = 2 * (F t).count 1 → Balanced (F t)) := by
    have size : (F t).card = 18 := by
      dsimp only [F]
      rw [card_rowBag, Fintype.card_sum, Fintype.card_option,
        n]
    have twice : 2 ≤ (F t).count 1 := by
      dsimp only [F]
      rw [lag_count, ite_eq_left rfl]
      omega
    have no := fun (u : ℂ) (hu : u ∈ roots k) (Z : Multiset ℂ) (cyc : Cycles k Z) =>
      bound.no_seven ko (least_three ko dv) (all t) size hu cyc
    exact compare_list ko (least_three ko dv) no (support ko dv n hp t) size twice
      (corrected_product ko.pos.ne' hp.1.1 hp.1.2.1 t) (cyc t (Finset.mem_erase.mp ht).1)
  have sums : (∑ t ∈ I, primitive (F t)) = ∑ t ∈ I, 2 * (F t).count 1 := by
    have a := (root_primitive 3 (by decide)).pow_eq_one
    have b : (root 3 ^ 2) ^ 3 = 1 := by rw [pow_right_comm, a, one_pow]
    simp only [I, F, primitive, Finset.sum_add_distrib, total ko dv n hp a, total ko dv n hp b,
      two_mul]
  intro t ne
  have hit : t ∈ I := Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩
  exact (each t hit).2
    ((Finset.sum_eq_sum_iff_of_le (fun i h => (each i h).1)).mp sums t hit)

end ConductorDescent.Interval.Triangles
