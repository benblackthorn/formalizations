module

public import Cyc22SixColumnSign

/-!
# Read the two disjoint powers on every label, including the two excluded ones
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {G : Grid} {P : Quintic} {m n : F}

theorem Pencil.powers (s : Pencil G P m n) :
    ∃ h : F, h^2 = 1 ∧
      (∀ r : F, h+h*r ∈ G.C ↔ r^5 = -1) ∧
      (∀ r : F, h+h*r ∈ G.D ↔ r^5 = 1 ∧ r ≠ -2) := by
  obtain ⟨h,hh,hc,hd⟩ := s.signed
  have hp (r : F) : (h+h*r-h)^5 = h*r^5 := by
    rw [add_sub_cancel_left,mul_pow,fifth_unit hh]
  have h1 (r : F) (hr : h+h*r ∈ G.C) : r^5 = -1 := by
    have e := hc _ hr
    rw [hp] at e
    apply mul_left_cancel₀ (unit_ne hh)
    rw [e,mul_neg_one]
  have h2 (r : F) (hr : h+h*r ∈ G.D) : r^5 = 1 ∧ r ≠ -2 := by
    have e := hd _ hr
    rw [hp] at e
    refine ⟨?_,((G.holes hh r).mp (Finset.mem_union_right _ hr)).2⟩
    apply mul_left_cancel₀ (unit_ne hh)
    rw [e,mul_one]
  refine ⟨h,hh,?_,?_⟩
  · intro r
    refine ⟨h1 r,?_⟩
    intro hr
    have hn : r ≠ 0 := by
      intro hz
      rw [hz] at hr
      exact (by decide : (0:F)^5 ≠ -1) hr
    have he : r ≠ -2 := by
      intro hz
      rw [hz] at hr
      exact (by decide : (-2:F)^5 ≠ -1) hr
    rcases Finset.mem_union.mp ((G.holes hh r).mpr ⟨hn,he⟩) with a | a
    · exact a
    · exact ((show (1:F) ≠ -1 by decide) ((h2 r a).1.symm.trans hr)).elim
  · intro r
    refine ⟨h2 r,?_⟩
    rintro ⟨hr,he⟩
    have hn : r ≠ 0 := by
      intro hz
      rw [hz] at hr
      exact (by decide : (0:F)^5 ≠ 1) hr
    rcases Finset.mem_union.mp ((G.holes hh r).mpr ⟨hn,he⟩) with a | a
    · exact ((show (1:F) ≠ -1 by decide) (hr.symm.trans (h1 r a))).elim
    · exact a

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
end
