module

public import ConductorDescent.Applications.CensusWords

/-!
# Changes of coordinates on the words

The adjoint reverses time and negates the digit. In the transformed
lag list this amounts to a permutation of sites only.
-/

public section

namespace ConductorDescent.Census

/-- Translate one word in time. -/
@[expose]
def shift (u : ZMod 24) (w : Word) : Word := fun x => w (x + u)

/-- Translate the two words independently. -/
@[expose]
def translate (u v : ZMod 24) (P : Words) : Words := (shift u P.1, shift v P.2)

/-- The adjoint of a digit word. -/
@[expose]
def adjoint (w : Word) : Word := fun x => -w (-x)

/-- Common time dilation. -/
@[expose]
def dilate (m : ZMod 24) (P : Words) : Words :=
  (fun x => P.1 (m * x), fun x => P.2 (m * x))

/-- Common alphabet multiplication. -/
@[expose]
def scale (k : ZMod 5) (P : Words) : Words :=
  (fun x => k * P.1 x, fun x => k * P.2 x)

variable {P : Words}

theorem count_pre (w : Word) (d : ZMod 5) (e : Equiv.Perm (ZMod 24)) :
    count (fun x => w (e x)) d = count w d := by
  rw [count, count, Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp e (fun x => if w x = d then 1 else 0)

private theorem shift_count (w : Word) (u t : ZMod 24) (d : ZMod 5) :
    count (difference (shift u w) t) d = count (difference w t) d := by
  have he : difference (shift u w) t = shift u (difference w t) := by
    funext x
    rw [difference, shift, shift, shift, difference, add_right_comm x t u]
  rw [he]
  exact count_pre _ _ (Equiv.addRight u)

theorem Valid.translate (h : Valid P) (u v : ZMod 24) : Valid (translate u v P) := by
  have hb {w : Word} (b : Balanced w) (z : ZMod 24) : Balanced (shift z w) :=
    fun d => by rw [show count (shift z w) d = count w d from
      count_pre w d (Equiv.addRight z)]; exact b d
  refine ⟨hb h.1 u, hb h.2.1 v, fun t ht d => ?_⟩
  simp only [Census.translate, shift_count]
  exact h.2.2 t ht d

private theorem adjoint_count (w : Word) (t : ZMod 24) (d : ZMod 5) :
    count (difference (adjoint w) t) d = count (difference w t) d := by
  let e := (Equiv.addRight t).trans (Equiv.neg (ZMod 24))
  have he : difference (adjoint w) t = fun x => difference w t (e x) := by
    funext x
    change -w (-x) - -w (-(x + t)) = w (-(x + t)) - w (-(x + t) + t)
    rw [neg_sub_neg, neg_add, add_assoc, neg_add_cancel, add_zero]
  rw [he]
  exact count_pre _ _ e

private theorem adjoint_balance {w : Word} (h : Balanced w) : Balanced (adjoint w) := by
  intro d
  have he : count (adjoint w) d = count w (-d) := by
    rw [← count_pre w (-d) (Equiv.neg (ZMod 24))]
    simp only [count, adjoint, Equiv.neg_apply, neg_eq_iff_eq_neg]
  rw [he]
  simpa only [neg_eq_zero] using h (-d)

theorem Valid.first_adjoint (h : Valid P) : Valid (adjoint P.1, P.2) := by
  refine ⟨adjoint_balance h.1, h.2.1, fun t ht d => ?_⟩
  rw [adjoint_count]
  exact h.2.2 t ht d

theorem Valid.swap (h : Valid P) : Valid P.swap := by
  refine ⟨h.2.1, h.1, fun t ht d => ?_⟩
  rw [Nat.add_comm (count _ _)]
  exact h.2.2 t ht d

theorem Valid.second_adjoint (h : Valid P) : Valid (P.1, adjoint P.2) :=
  h.swap.first_adjoint.swap

end ConductorDescent.Census
