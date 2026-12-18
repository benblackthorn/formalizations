module

public import ConductorDescent.Census24.OddCandidates
import ConductorDescent.Boundary.Roots

/-!
# A putative lift at prescribed inventories

Keep the completed counts and the pooled lag equations together
with the two slot lists. The ambient complex pair is needed only
to obtain the initial multiplicity restriction.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q : ℕ}

/-- An impure solution of the integer equations at the displayed slots. -/
structure Trial (xs ys : Slots q) : Prop where
  active : ∃ x ∈ xs ++ ys, x ≠ 0
  paired : Paired (xs ++ ys)
  realized : ∃ u v : Word q, Complete u ∧ Complete v ∧
    Pooled u v ∧ Listed u xs ∧ Listed v ys

variable [NeZero q] {xs ys : Slots q}

theorem pure_of_absent (hq : q.Coprime 5) (h : ∀ xs ys : Slots q, ¬Trial xs ys) :
    PureAt q := by
  intro A B hp ha hb
  have hζ := Boundary.root_primitive (5*q) (NeZero.ne _)
  obtain ⟨u,hu⟩ := readable hζ ha
  obtain ⟨v,hv⟩ := readable hζ hb
  have cu := hu.complete hζ hp.2.2.1
  have cv := hv.complete hζ hp.2.2.2.1
  have cp := pooled_of_split hζ hu hv hp
  obtain ⟨xs,hx⟩ := listed cu
  obtain ⟨ys,hy⟩ := listed cv
  have hd := paired cu cv (dense_of_split hζ hu hv hp) hx hy
  by_contra hn
  refine h xs ys ⟨?_,hd,u,v,cu,cv,cp,hx,hy⟩
  by_contra hh
  push Not at hh
  exact hn ⟨hu.pure hζ ((hx.pure hq cu).mpr fun x hm => hh x (List.mem_append_left _ hm)),
    hv.pure hζ ((hy.pure hq cv).mpr fun y hm => hh y (List.mem_append_right _ hm))⟩

theorem Trial.candidate (h : Trial xs ys) (hq : q.Coprime 5) (hc : Criterion 2) :
    Candidate xs ys := by
  obtain ⟨u,v,hu,hv,hp,ha,hb⟩ := h.realized
  exact OddLabels.candidate hq hc hu hv hp ha hb h.active h.paired

omit [NeZero q] in
theorem Trial.length (h : Trial xs ys) : xs.length = 4 ∧ ys.length = 4 := by
  obtain ⟨_,_,_,_,_,ha,hb⟩ := h.realized
  exact ⟨ha.length,hb.length⟩

omit [NeZero q] in
theorem Trial.swap (h : Trial xs ys) : Trial ys xs := by
  obtain ⟨x,hx,hn⟩ := h.active
  obtain ⟨u,v,hu,hv,hp,ha,hb⟩ := h.realized
  refine ⟨⟨x,?_,hn⟩,?_,v,u,hv,hu,?_,hb,ha⟩
  · simpa only [List.mem_append, or_comm] using hx
  · intro a he
    simpa only [List.count_append, Nat.add_comm] using h.paired a he
  intro t d e he
  rw [add_comm, hp t d e he, add_comm]

end ConductorDescent.Census24.OddLabels
