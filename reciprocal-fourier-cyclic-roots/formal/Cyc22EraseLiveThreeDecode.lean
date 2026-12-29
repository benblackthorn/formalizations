module

public import Cyc22EraseLiveThreeNormalize

public section

/- Normalized addresses have P={0,1}, I={0,1,y}; neither the other
   oriented dyad nor the third shared slot is inferred from a count. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree
open scoped BigOperators Classical

/-- Support formed from prescribed even and odd residue layers. -/
@[expose] def occupy (low high : Finset Axis) : Finset G :=
  Finset.univ.filter (fun k => if k.val % 2 = 1 then (k.val : Axis) ∈ high
    else (k.val : Axis) ∈ low)

theorem occupy_even (low high : Finset Axis) (x : Axis) :
    ev x ∈ occupy low high ↔ x ∈ low := by
  have a : ∀ x : Axis, (ev x).val%2 ≠ 1 := by decide
  have b : ∀ x : Axis, ((ev x).val : Axis) = x := by decide
  simp only [occupy, Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_right (a x), b]

theorem occupy_odd (low high : Finset Axis) (x : Axis) :
    od x ∈ occupy low high ↔ x ∈ high := by
  have a : ∀ x : Axis, (od x).val%2 = 1 := by decide
  have b : ∀ x : Axis, ((od x).val : Axis) = x := by decide
  simp only [occupy, Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_left (a x), b]

theorem split_keys : ∀ k : G, ∃ x : Axis, k = ev x ∨ k = od x := by decide

theorem recover_row (R : Finset G) :
    R = occupy ((missed R ∪ alone R)ᶜ) (doubled R ∪ alone R) := by
  ext k
  obtain ⟨x,hx|hx⟩ := split_keys k
  · rw [hx,occupy_even]
    by_cases e : ev x ∈ R <;> by_cases o : od x ∈ R <;> simp [missed,alone,e,o]
  · rw [hx,occupy_odd]
    by_cases e : ev x ∈ R <;> by_cases o : od x ∈ R <;> simp [doubled,alone,e,o]

theorem recover_col (C : Finset G) : C = occupy (holes C)ᶜ (short C) := by
  ext k
  obtain ⟨x,hx|hx⟩ := split_keys k
  · rw [hx,occupy_even]
    simp [holes]
  · rw [hx,occupy_odd]
    simp [short]

/-- Normalized dyad consisting of zero and one. -/
@[expose] def P : Dyad := (0,1)
/-- Triad extending the normalized dyad by the key y. -/
@[expose] def I (y : Axis) : Triad := (0,1,y)

theorem short_key {S : Finset Axis} (c : S.card = 3) (e : 0 ∈ S) (o : 1 ∈ S) :
    ∃ y : Axis, Separate (I y) ∧ S = Triple.triple (I y) := by
  have a : (1 : Axis) ∈ S.erase 0 := Finset.mem_erase.mpr ⟨by decide,o⟩
  have x := Finset.card_erase_add_one e
  have z := Finset.card_erase_add_one a
  obtain ⟨y,t⟩ := Finset.card_eq_one.mp
    (show ((S.erase 0).erase 1).card = 1 by
      exact Nat.succ.inj (Nat.succ.inj ((congrArg Nat.succ z).trans (x.trans c))))
  have h : y ∈ (S.erase 0).erase 1 := by rw [t]; exact Finset.mem_singleton_self _
  obtain ⟨no,ha⟩ := Finset.mem_erase.mp h
  have ne := (Finset.mem_erase.mp ha).1
  refine ⟨y,⟨show (0 : Axis) ≠ 1 by decide,Ne.symm ne,Ne.symm no⟩,?_⟩
  change S = insert 0 (insert 1 ({y} : Finset Axis))
  rw [← t,Finset.insert_erase a,Finset.insert_erase e]

/-- Row keys from the two dyads and their common additional set. -/
@[expose] def Rkeys (r : Dyad) (M : Finset Axis) : Finset G :=
  occupy (Triple.pair r ∪ M)ᶜ (Triple.pair P ∪ M)

/-- Column keys with the normalized odd triad and the other triad excluded evenly. -/
@[expose] def Ckeys (y : Axis) (s : Triad) : Finset G :=
  occupy (Triple.triple s)ᶜ (Triple.triple (I y))

/-- Separated dyads and middle set with prescribed sizes and admissible triad overlap. -/
structure Legal (r : Dyad) (M : Finset Axis) (y : Axis) (s : Triad) : Prop where
  distinct : r.1 ≠ r.2
  cards : M.card = 2 ∨ M.card = 3
  pq : Disjoint (Triple.pair P) (Triple.pair r)
  pm : Disjoint (Triple.pair P) M
  qm : Disjoint (Triple.pair r) M
  first : Separate (I y)
  last : Separate s
  overlap :
    let k := (Triple.triple (I y) ∩ Triple.triple s).card
    k = 0 ∨ k = 2 ∨ k = 3

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree
end
