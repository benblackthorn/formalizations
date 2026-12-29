module

import Cyc22TinyLabels
public import Cyc22TinyTwoLocations

public section

open Cyc22.Shared93 renaming Key → Z

open Cyc22.Shared93 renaming cyclic → period

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Tiny.Original
open scoped BigOperators Classical

open Dyad
open Cyc22Tiny11.TwoHits

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

private theorem mask_sum (A : Finset G) (f : Z → ℂ) :
    (∑ j : Z, if mask A j then f j else 0) = ∑ j ∈ layer (Aᶜ) false, f j := by
  let S := layer (Aᶜ) false
  let g (j : Key) := if j ∈ S then f j else 0
  calc
    _ = ∑ j : Z, g (keys j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have same : keys j = (j : Key) := rfl
      rw [same]
      by_cases h : j ∈ layer (Aᶜ) false
      · simp [g,S,mask,h]
        exact fun hh => (hh h).elim
      · simp [g,S,mask,h]
        exact fun hh => (h hh).elim
    _ = ∑ j : Key, g j := Equiv.sum_comp keys g
    _ = ∑ j ∈ S, f j := by
      have small : ∑ j ∈ S, g j = ∑ j : Key, g j :=
        Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [g,hj]
      rw [← small]
      exact Finset.sum_congr rfl fun j hj => ite_eq_left hj

/-- Inverse at the original l, before modulation. The frequency bit is false;
    the time bit d may be either one. -/
theorem read_inverse (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (empty : (paired (Aᶜ)).card = 0) (d : Bool) {a b c : Z}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (sites : layer V d = {a,b,c})
    (l : Z) (hole : l ∉ layer V (!d)) :
    observed (q^12) (mask A) a b c (component x d) l = 11 * component x d l := by
  unfold observed
  rw [mask_sum]
  refine Eq.trans ?_ (Trace.stripe_sum hq hx d false l hole)
  refine Finset.sum_congr rfl fun j hj => ?_
  have off := Disjoint.other_zero (A := A) empty false j hj
  have hit := Trace.stripe_pair hq hx d false j off
  have read : shortWave q (component x d) j = wave3 (q^12) a b c (component x d) j :=
    Quartic.three_read hq hx d a b c ab ac bc sites j
  rw [hit,read]; rfl

theorem site_off (S : Finset G) (d : Bool) (l : Z) (h : l ∈ paired (Sᶜ)) :
    l ∉ layer S d := by
  intro present
  have comp := ((paired_iff (Sᶜ) d l).mp h).1
  exact (Finset.mem_compl.mp ((in_layer _ _ _).mp comp)) ((in_layer _ _ _).mp present)

/-- The actual short coefficients, scaled by the actual empty frequency k,
    satisfy the three-slot equations at every original outside hole. -/
theorem ordered_equations (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (one : ExactSupport x V) (empty : (paired (Aᶜ)).card = 0)
    (d : Bool) {a b c k : Z} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (sites : layer V d = {a,b,c}) (short : a ∈ layer V d) (solo : a ∉ layer V (!d))
    (vac : k ∈ vacant A) :
    Equations (q^12) (moveMask (mask A) k) a b c
      (Cyc22Tiny11.TwoHits.weights (q^12) a b c k (component x d)) (fun l => l ∈ paired (Vᶜ)) := by
  refine modulated (period hq) (Tiny.nontrivial_key hq) ?_ ?_
    (read_inverse hq hx empty d ab ac bc sites a solo) ?_
  · exact (one _).mpr ((in_layer _ _ _).mp short)
  · have read : shortWave q (component x d) k = wave3 (q^12) a b c (component x d) k :=
      Quartic.three_read hq hx d a b c ab ac bc sites k
    exact read.symm.trans (empty_key hq hx d k vac)
  · intro l hl
    have off : component x d l = 0 :=
      hx.1 (tag d l) (fun bad => site_off V d l hl ((in_layer V d l).mpr bad))
    rw [read_inverse hq hx empty d ab ac bc sites l (site_off V (!d) l hl),off,mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Tiny.Original
end
