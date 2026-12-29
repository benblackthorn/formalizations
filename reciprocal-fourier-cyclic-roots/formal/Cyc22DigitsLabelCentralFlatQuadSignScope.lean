module

public import Cyc22DigitsLabelCentralFlatQuadSignChoice

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

/-- Internal nodes do not evaluate a sign test. A terminal
evaluation occurs precisely when all requested keys are chosen. -/
@[expose] def gateTree : List F → ℕ → Keys → Bool
  | [],0,P => decide (proposed P)
  | [],_+1,_ => true
  | _::_,0,P => decide (proposed P)
  | x::xs,j+1,P => gateTree xs (j+1) P && gateTree xs j (insert x P)

theorem tip_cost (xs : List F) (P : Keys) :
    gateTree xs 0 P = true ↔ proposed P := by
  cases xs <;> simp only [gateTree,decide_eq_true_eq]

theorem branch {x : F} {xs : List F} {k : ℕ} {P : Keys}
    (a : gateTree xs (k+1) P = true) (b : gateTree xs k (insert x P) = true) :
    gateTree (x::xs) (k+1) P = true := by
  rw [gateTree,a,b]; rfl

theorem all_negative (xs : List F) (j : ℕ) (P N : Keys)
    (hc : N.card = j) (ha : ∀ x ∈ N, x ∈ xs) (hs : gateTree xs j P = true) :
    proposed (P ∪ N) := by
  induction xs generalizing j P N with
  | nil =>
    have hn : N = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun x hx => by simpa using ha x hx)
    subst N
    rw [Finset.card_empty] at hc
    subst j
    rw [Finset.union_empty]
    exact (tip_cost _ P).mp hs
  | cons x xs ih =>
    cases j with
    | zero =>
      rw [Finset.card_eq_zero.mp hc,Finset.union_empty]
      exact (tip_cost _ P).mp hs
    | succ k =>
      rw [gateTree,Bool.and_eq_true] at hs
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

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
