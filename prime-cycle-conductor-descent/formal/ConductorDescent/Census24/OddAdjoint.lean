module

public import ConductorDescent.Census24.OddAction

/-!
# Independent negation of the slot lists

Negating the digits and reversing time permutes the directed
differences within each lag. This permits choosing an orientation
of the labels independently on the two rows.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q : ℕ} {u v : Word q} {xs ys : Slots q}

private def adj (u : Word q) : Word q := fun i => -u (-i)

private theorem adj_fixed (u : Word q) (a : Digit q) : fixed (adj u) a = fixed u (-a) := by
  simp only [fixed, number, adj, neg_eq_iff_eq_neg, mark, neg_zero]
  exact congrArg (· + mark a) (Equiv.sum_comp (Equiv.neg (ZMod 24))
    (fun i => if u i = -a then 1 else 0))

private theorem complete (hu : Complete u) : Complete (adj u) := by
  intro a b h
  change fixed _ _ = fixed _ _
  rw [adj_fixed, adj_fixed]
  exact hu _ _ (by rw [mul_neg, mul_neg, h])

private theorem lag (u : Word q) (t : ZMod 24) (a : Digit q) :
    fixed (differences (adj u) t) a = fixed (differences u t) a := by
  have hh (i : ZMod 24) : differences (adj u) t i = differences u t (t-i) := by
    simp only [differences, adj, neg_sub_neg, neg_sub, sub_right_comm t i t,
      sub_self, zero_sub]
  simp only [fixed, number, hh]
  exact congrArg (· + mark a) (Equiv.sum_comp (Equiv.subLeft t)
    (fun i => if differences u t i = a then 1 else 0))

private theorem pooled (h : Pooled u v) : Pooled (adj u) v := by
  rw [pooled_iff] at h ⊢
  intro t ht a b he
  rw [lag, lag]
  exact h _ ht _ _ he

private theorem count (xs : Slots q) (x : ZMod q) :
    (xs.map Neg.neg).count x = xs.count (-x) := by
  have h := List.count_map_of_injective xs Neg.neg neg_injective (-x)
  rwa [neg_neg] at h

variable [NeZero q]

theorem Trial.left (h : Trial xs ys) (hq : q.Coprime 5) : Trial (xs.map Neg.neg) ys := by
  obtain ⟨x,hx,hn⟩ := h.active
  obtain ⟨u,v,hu,hv,hp,ha,hb⟩ := h.realized
  refine ⟨?_,?_,adj u,v,complete hu,hv,pooled hp,?_,hb⟩
  · rcases List.mem_append.mp hx with hi|hi
    · exact ⟨-x,List.mem_append_left _ (List.mem_map_of_mem hi),neg_ne_zero.mpr hn⟩
    exact ⟨x,List.mem_append_right _ hi,hn⟩
  · intro a he
    have ht := h.paired a he
    simp only [List.count_append, count, neg_neg] at ht ⊢
    omega
  refine ha.change hq hu (complete hu) neg_injective neg_zero ?_
  intro a
  exact card_equiv (Equiv.neg _) fun i => by
    simp only [mem_sites, adj, map_neg, neg_inj, Equiv.neg_apply]

end ConductorDescent.Census24.OddLabels
