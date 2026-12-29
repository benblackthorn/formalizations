module

public import Cyc22PlaneExpansion

/-! Cyclic and transitive border identities on the original ordered coordinate triples. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- A directed triangular order of the three short-band coordinates. -/
abbrev CycleView (a b c : F) : Prop :=
  tone (a - b) = 1 ∧ tone (b - c) = 1 ∧ tone (c - a) = 1

/-- An order with the source first and the sink last. -/
abbrev SourceView (a b c : F) : Prop :=
  tone (a - b) = 1 ∧ tone (a - c) = 1 ∧ tone (b - c) = 1

theorem distinct_of_sign {a b : F} (h : tone (a - b) = 1) : a ≠ b := by
  intro e
  rw [e, sub_self, tone_zero] at h
  omega

theorem cycle_sep {a b c : F} (h : CycleView a b c) : Separated a b c :=
  ⟨distinct_of_sign h.1, (distinct_of_sign h.2.2).symm, distinct_of_sign h.2.1⟩

theorem source_sep {a b c : F} (h : SourceView a b c) : Separated a b c :=
  ⟨distinct_of_sign h.1, distinct_of_sign h.2.1, distinct_of_sign h.2.2⟩

theorem reversed {a b : F} (h : tone (a - b) = 1) : tone (b - a) = -1 := by
  rw [opposite_key, h]

theorem cyclic_borders {a b c : F} (h : CycleView a b c) :
    viewAt a b c a = ⟨0, 1, -1⟩ ∧ viewAt a b c b = ⟨-1, 0, 1⟩ ∧
    viewAt a b c c = ⟨1, -1, 0⟩ := by
  simp [viewAt, tone_zero, h.1, h.2.1, h.2.2, reversed h.1,
    reversed h.2.1, reversed h.2.2]

theorem source_borders {a b c : F} (h : SourceView a b c) :
    viewAt a b c a = ⟨0, 1, 1⟩ ∧ viewAt a b c b = ⟨-1, 0, 1⟩ ∧
    viewAt a b c c = ⟨-1, -1, 0⟩ := by
  simp [viewAt, tone_zero, h.1, h.2.1, h.2.2, reversed h.1,
    reversed h.2.1, reversed h.2.2]

theorem cyclic_origin {a b c : F} (h : a + c = 2 * b) : skew a b c = 0 := by
  let f := fun x : F => tone (x - a) * tone (x - b) * tone (x - c)
  have u : (∑ x : F, -f x) = ∑ x : F, f x := by
    apply Finset.sum_bij (fun x _ => 2 * b - x)
    · exact fun _ _ => Finset.mem_univ _
    · intro x _ y _ e
      simpa only [sub_sub_cancel] using congrArg (fun w : F => 2 * b - w) e
    · exact fun y _ => ⟨2 * b - y, Finset.mem_univ _, sub_sub_cancel _ _⟩
    · intro x _
      dsimp only [f]
      rw [show 2 * b - x - a = -(x - c) by rw [← h]; ring,
        show 2 * b - x - b = -(x - b) by ring,
        show 2 * b - x - c = -(x - a) by rw [← h]; ring,
        tone_neg, tone_neg, tone_neg]
      ring
  rw [Finset.sum_neg_distrib] at u
  change (∑ x, f x) = 0
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
