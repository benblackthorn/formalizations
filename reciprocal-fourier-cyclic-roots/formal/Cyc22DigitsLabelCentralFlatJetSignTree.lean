module

public import Cyc22DigitsLabelCentralFlatJetFrameCut
import Mathlib.Tactic.IntervalCases

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Internal nodes do not evaluate a sign test. A terminal
evaluation occurs precisely when all requested keys are chosen. -/
@[expose] def signTree : List F → ℕ → Keys → Bool
  | [],0,P => decide (ScalarAllowed P)
  | [],_+1,_ => true
  | _::_,0,P => decide (ScalarAllowed P)
  | x::xs,j+1,P => signTree xs (j+1) P && signTree xs j (insert x P)

theorem tip_guard (xs : List F) (P : Keys) :
    signTree xs 0 P = true ↔ ScalarAllowed P := by
  cases xs <;> simp only [signTree,decide_eq_true_eq]

theorem fork {x : F} {xs : List F} {k : ℕ} {P : Keys}
    (a : signTree xs (k+1) P = true) (b : signTree xs k (insert x P) = true) :
    signTree (x::xs) (k+1) P = true := by
  rw [signTree,a,b]; rfl

theorem step_union {x : F} {N : Keys} (P : Keys) (h : x ∈ N) :
    insert x P ∪ N.erase x = P ∪ N := by
  ext y
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_erase]
  by_cases he : y = x
  · subst y
    simp [h]
  simp [he]

theorem all_signed (xs : List F) (j : ℕ) (P N : Keys)
    (hc : N.card = j) (ha : ∀ x ∈ N, x ∈ xs) (hs : signTree xs j P = true) :
    ScalarAllowed (P ∪ N) := by
  induction xs generalizing j P N with
  | nil =>
    have hn : N = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun x hx => by simpa using ha x hx)
    subst N
    rw [Finset.card_empty] at hc
    subst j
    rw [Finset.union_empty]
    exact (tip_guard _ P).mp hs
  | cons x xs ih =>
    cases j with
    | zero =>
      rw [Finset.card_eq_zero.mp hc,Finset.union_empty]
      exact (tip_guard _ P).mp hs
    | succ k =>
      rw [signTree,Bool.and_eq_true] at hs
      by_cases hx : x ∈ N
      · rw [← step_union P hx]
        refine ih k (insert x P) (N.erase x) ?_ ?_ hs.2
        · rw [Finset.card_erase_of_mem hx,hc]; rfl
        intro y hy
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hy
        exact (List.mem_cons.mp (ha y hm)).resolve_left hne
      refine ih (k+1) P N hc ?_ hs.1
      intro y hy
      exact (List.mem_cons.mp (ha y hy)).resolve_left (fun e => hx (e ▸ hy))

/-- List of the nine residues other than zero and one. -/
abbrev nineSites : List F := [2,3,4,5,6,7,8,9,10]

theorem nine_cover {x : F} (h : x ≠ 0) (k : x ≠ 1) : x ∈ nineSites := by
  have he : ∀ r : F, r ≠ 0 → r ≠ 1 → r ∈ nineSites := by
    intro r
    have hl := ZMod.val_lt r
    rw [← ZMod.natCast_zmod_val r]
    generalize r.val = n at hl ⊢
    interval_cases n <;> decide
  exact he x h k

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
