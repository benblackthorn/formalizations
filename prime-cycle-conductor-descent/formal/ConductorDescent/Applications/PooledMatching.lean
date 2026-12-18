module

public import ConductorDescent.Applications.PooledAdmissible
public import ConductorDescent.Applications.PooledShape
import ConductorDescent.Applications.PooledAdjoint

/-!
# Interpreting the exceptional mask

An independent adjoint on either row and an exchange preserve
the normalized equations. Thus a successful match produces
actual rows in the specified order and orientations.
-/

public section

namespace ConductorDescent.Pooled

/-- Some normalized pair with the two specified patterns. -/
@[expose]
def Occurs (L R : List ℕ) : Prop :=
  ∃ A B ζ u v, Presentation A B ζ u v ∧ Shape u L ∧ Shape v R

variable {A B A' B' : CyclicTime 29 → ℂ} {ζ : ℂ} {u v : Word}
    {t r : ℕ} {x L R : List ℕ}

private theorem reverse_subset (h : Positive x) (hl : L ⊆ signed x) :
    reverseSigns L ⊆ signed x := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  have hb := h.signed_lt (hl hj)
  rcases signed_iff.mp (hl hj) with rfl | he | ⟨k, hk, rfl⟩
  · exact signed_iff.mpr (Or.inl (by decide))
  · have := h.bound j he
    exact signed_iff.mpr (Or.inr (Or.inr ⟨j, he, by omega⟩))
  have := h.bound k hk
  rw [show (25 - (25 - k)) % 25 = k by omega]
  exact signed_iff.mpr (Or.inr (Or.inl hk))

private theorem Reading.choose (h : Reading u v x t) (p : Presentation A B ζ u v)
    (hr : r < 2) (hl : L ⊆ signed x) (ho : (oriented x r L).testBit t = true) :
    ∃ C w, Equivalent (row A B r) C ∧ MarkedRow C 5 ζ w ∧ Shape w L := by
  have hm := (p.select hr).left
  rw [oriented, Nat.testBit_or, Bool.or_eq_true] at ho
  rcases ho with ho | ho
  · exact ⟨_, _, ⟨id, id, fun _ => rfl⟩, hm, h.direct_shape hr hl ho⟩
  exact ⟨_, _, equivalent_adjoint _, marked_adjoint hm p.root,
    (h.direct_shape hr (reverse_subset h.toPositive hl) ho).opposite
      (fun _ hi => h.signed_lt (hl hi))⟩

private theorem exchange_rows (hn : (A, B) ∈ normalizedPairs 125 (CyclicTime 29))
    (ha : Equivalent A A') (hb : Equivalent B B') :
    (A', B') ∈ normalizedPairs 125 (CyclicTime 29) := by
  refine ⟨⟨ha.letter hn.1.1, hb.letter hn.1.2.1, fun t ht => ?_⟩,
    ha.sum hn.2.1, hb.sum hn.2.2⟩
  change autocorrelation A' t + autocorrelation B' t = _
  rw [ha.lag, hb.lag]
  exact hn.1.2.2 t ht

private theorem Reading.arranged (h : Reading u v x t) (p : Presentation A B ζ u v)
    (hl : L ⊆ signed x) (hr : R ⊆ signed x) (hi : r < 2)
    (ha : (oriented x r L).testBit t = true) (hb : (oriented x (1 - r) R).testBit t = true) :
    Occurs L R := by
  obtain ⟨C, w, he, hm, hs⟩ := h.choose p hi hl ha
  obtain ⟨D, z, hf, hn, ht⟩ := h.choose p (by omega : 1 - r < 2) hr hb
  exact ⟨C, D, ζ, w, z, ⟨exchange_rows (p.select hi).normalized he hf, p.root, hm, hn⟩, hs, ht⟩

theorem Reading.matched_at (h : Reading u v x t) (p : Presentation A B ζ u v)
    (hl : L ⊆ signed x) (hr : R ⊆ signed x) (hm : (matched x L R).testBit t = true) :
    Occurs L R := by
  simp only [matched, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hm
  rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact h.arranged p hl hr (by decide : 0 < 2) ha hb
  exact h.arranged p hl hr (by decide : 1 < 2) ha hb

end ConductorDescent.Pooled
