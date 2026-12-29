module

public import Cyc22SquareTideOrbitSum

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

namespace Coast
open Recovery
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- The eleven keys in increasing order of their least nonnegative representatives. -/
@[expose] def indices : List Key := [0,1,2,3,4,5,6,7,8,9,10]

/-- List the keys of N in their order in indices. -/
@[expose] def orderedKeys (N : Finset Key) := indices.filter (fun a => decide (a∈N))

theorem all_indices : ∀ i : Key,i∈indices := by decide
theorem unique_indices : indices.Nodup := by decide

theorem on_keys (N : Finset Key) (i : Key) :
    i∈orderedKeys N ↔ i∈N := by simp [orderedKeys,all_indices]

theorem key_distinct (N : Finset Key) : (orderedKeys N).Nodup :=
  List.Nodup.filter _ unique_indices

theorem key_length (N : Finset Key) : (orderedKeys N).length=N.card := by
  have e : (orderedKeys N).toFinset=N := by
    ext i
    rw [List.mem_toFinset,on_keys]
  rw [← List.toFinset_card_of_nodup (key_distinct N),e]

/-- The key at position i in the ordered list for N, with zero outside the list. -/
@[expose] def keyAt (N : Finset Key) {s : ℕ} (i : Fin s) : Key :=
  if h : i.val<(orderedKeys N).length then (orderedKeys N).get ⟨i.val,h⟩ else 0

theorem slot_in {s : ℕ} {N : Finset Key} (h : N.card=s) (i : Fin s) :
    i.val<(orderedKeys N).length := by rw [key_length,h]; exact i.isLt

theorem keyAt_mem {s : ℕ} {N : Finset Key} (h : N.card=s) (i : Fin s) :
    keyAt N i∈N := by
  rw [keyAt,dite_eq_left (slot_in h i),←on_keys]
  exact List.get_mem _ _

theorem keyAt_inj {s : ℕ} {N : Finset Key} (h : N.card=s) :
    Function.Injective (keyAt N (s:=s)) := by
  intro i j e
  rw [keyAt,keyAt,dite_eq_left (slot_in h i),dite_eq_left (slot_in h j)] at e
  have indices := (key_distinct N).get_inj_iff.mp e
  have values := congrArg Fin.val indices
  exact Fin.ext values

theorem keyAt_surj {s : ℕ} {N : Finset Key} (h : N.card=s) {a : Key}
    (k : a∈N) : ∃ i : Fin s,keyAt N i=a := by
  obtain ⟨j,e⟩ := List.mem_iff_get.mp ((on_keys N a).mpr k)
  let i : Fin s := ⟨j.val,by rw [←h,←key_length]; exact j.isLt⟩
  refine ⟨i,?_⟩
  rw [keyAt,dite_eq_left (slot_in h i)]
  exact e

theorem keyAt_sum {s : ℕ} {N : Finset Key} (h : N.card=s) (f : Key → Key) :
    (∑ j : Fin s,f (keyAt N j))=∑ n∈N,f n := by
  refine Finset.sum_bij (fun j _ => keyAt N j) (fun j _ => keyAt_mem h j)
    (fun _ _ _ _ e => keyAt_inj h e) ?_ (fun _ _ => rfl)
  intro a k
  obtain ⟨i,e⟩ := keyAt_surj h k
  exact ⟨i,Finset.mem_univ _,e⟩

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
