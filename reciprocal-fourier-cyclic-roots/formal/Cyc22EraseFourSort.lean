module

public import Cyc22EraseFourForce
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Basic

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

theorem first {M : Finset Key} {n : ℕ} (h : M.card = n+1) :
    ∃ r T, M = insert r T ∧ T.card = n ∧ ∀ x ∈ T, r < x := by
  have ne : M.Nonempty := Finset.card_pos.mp (by rw [h]; exact Nat.succ_pos _)
  let r := M.min' ne
  have m : r ∈ M := Finset.min'_mem _ _
  refine ⟨r,M.erase r,(Finset.insert_erase m).symm,?_,?_⟩
  · rw [Finset.card_erase_of_mem m,h,Nat.add_sub_cancel]
  · intro x hx
    obtain ⟨xr,p⟩ := Finset.mem_erase.mp hx
    exact lt_of_le_of_ne (Finset.min'_le M x p) xr.symm

theorem increasing {M : Finset Key} (h : FourKeys M) :
    ∃ r s t u, Slice M r s t u ∧ 1 < r ∧ r < s ∧ s < t ∧ t < u := by
  obtain ⟨r,S,e,ss,rs⟩ := first (n:=3) h.size
  obtain ⟨s,T,f,st,ts⟩ := first (n:=2) ss
  obtain ⟨t,U,g,su,tu⟩ := first (n:=1) st
  obtain ⟨u,p⟩ := Finset.card_eq_one.mp su
  have m : r ∈ M := by rw [e]; exact Finset.mem_insert_self _ _
  have lo : 1 < r :=
    (by decide : ∀ x : Key, x ≠ 0 → x ≠ 1 → 1 < x) r
      (fun h' => h.zero (h' ▸ m)) (fun h' => h.one (h' ▸ m))
  have l : r < s := rs s (by rw [f]; exact Finset.mem_insert_self _ _)
  have m' : s < t := ts t (by rw [g]; exact Finset.mem_insert_self _ _)
  have n : t < u := tu u (by rw [p]; simp)
  refine ⟨r,s,t,u,⟨l.ne,(l.trans m').ne,(l.trans (m'.trans n)).ne,m'.ne,(m'.trans n).ne,n.ne,
    ?_⟩,lo,l,m',n⟩
  rw [e,f,g,p]

/-- Two exceptional index quadruples retained by the mass test. -/
abbrev Kept (r s t u : Key) :=
  (r = 3 ∧ s = 7 ∧ t = 8 ∧ u = 9) ∨ (r = 3 ∧ s = 4 ∧ t = 5 ∧ u = 9)

theorem literal {M : Finset Key} {r s t u : Key} (sel : Slice M r s t u)
    (h : Kept r s t u) : ∃ e : Bool, shape M = row e := by
  rw [sel.all]
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨false,by decide⟩
  · exact ⟨true,by decide⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
