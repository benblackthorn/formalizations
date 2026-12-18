module

public import ConductorDescent.Census24.OddRestrictions
public import ConductorDescent.Applications.PentagonDensity

/-!
# The inventory test

Combine the repeated-edge and sign obstructions with the
restriction from the first moment at an isolated label. The
multiplicity test counts occurrences in both rows together.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q : ℕ}

/-- No nonzero label occurs exactly once up to sign. -/
@[expose]
def Paired (zs : Slots q) : Prop :=
  ∀ x : ZMod q, x ≠ 0 → zs.count x + zs.count (-x) ≠ 1

/-- Remaining inventory pairs of a putative counterexample. -/
structure Candidate (xs ys : Slots q) : Prop where
  left : xs.length = 4
  right : ys.length = 4
  active : ∃ x ∈ xs ++ ys, x ≠ 0
  paired : Paired (xs ++ ys)
  signs : Rigid xs ys
  first : ∀ x y, ¬Single xs ys x y
  second : ∀ x y, ¬Single ys xs x y

variable [NeZero q] {u v : Word q} {xs ys : Slots q}

private theorem copies (hu : Complete u) (ha : Listed u xs) {x : ZMod q} (hx : x ≠ 0)
    {a : Digit q} (h : label q a = x) : number u a = xs.count x := by
  have hn : a ≠ 0 := fun he => hx (by rw [← h, he, map_zero])
  have he : label q (↑x.val) = x := by rw [map_natCast, ZMod.natCast_zmod_val]
  have hm : (↑x.val : Digit q) ≠ 0 := fun ht => hx (by rw [← he, ht, map_zero])
  have hc := hu _ _ (label_eq.mpr (h.trans he.symm))
  rw [show mark a = 0 from ite_eq_right hn, show mark (↑x.val : Digit q) = 0 from ite_eq_right hm,
    add_zero, add_zero] at hc
  rwa [ha.count]

theorem paired (hu : Complete u) (hv : Complete v) (hd : Dense u v)
    (ha : Listed u xs) (hb : Listed v ys) : Paired (xs ++ ys) := by
  intro x hx
  have he : label q (↑x.val) = x := by rw [map_natCast, ZMod.natCast_zmod_val]
  have hn : label q (-↑x.val) = -x := by rw [map_neg, he]
  have hc := hd x.val (fun h => hx (he.symm.trans (label_zero.mp h)))
  rw [copies hu ha hx he, copies hv hb hx he,
    copies hu ha (neg_ne_zero.mpr hx) hn, copies hv hb (neg_ne_zero.mpr hx) hn] at hc
  rwa [List.count_append, List.count_append]

theorem candidate (hq : q.Coprime 5) (hc : Criterion 2) (hu : Complete u) (hv : Complete v)
    (hp : Pooled u v) (ha : Listed u xs) (hb : Listed v ys)
    (hn : ∃ x ∈ xs ++ ys, x ≠ 0) (hd : Paired (xs ++ ys)) : Candidate xs ys := by
  refine ⟨ha.length,hb.length,hn,hd,rigid hq hc hu hv hp ha hb,
    repeated hq hu hv hp ha hb, repeated hq hv hu ?_ hb ha⟩
  intro t d e he
  rw [add_comm, hp t d e he, add_comm]

end ConductorDescent.Census24.OddLabels
