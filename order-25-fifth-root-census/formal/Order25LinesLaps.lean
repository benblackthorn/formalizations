module

public import Order25LinesMoments

public import Order25LinesStatement
import Mathlib.Data.Fintype.EquivFin

/-! Bound the return times that occur when the row permutation has no five-cycle. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit
open LegendrePairs.Order25.Lines renaming residues → labels5

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

/-- Apply the row permutation five times. -/
@[expose]
def fifth (r : Equiv.Perm F) : Equiv.Perm F :=
  (((r.trans r).trans r).trans r).trans r

/-- Apply the row permutation twelve times, three successive groups of four. -/
def twelve (r : Equiv.Perm F) : Equiv.Perm F :=
  let u := (r.trans r).trans (r.trans r)
  (u.trans u).trans u

/-- Evaluate the first five iterates of r at s, starting with the identity. -/
def laps (r : Equiv.Perm F) (s i : F) : F :=
  if i=0 then s else if i=1 then r s else if i=2 then r (r s)
  else if i=3 then r (r (r s)) else r (r (r (r s)))

/-- The row permutation is conjugate to translation by one and hence is a five-cycle. -/
@[expose]
def Winds (r : Equiv.Perm F) : Prop :=
  ∃ j : Equiv.Perm F, ∀ s, r (j s) = j (s+1)

/-- With no period 1,2,3,4, five successive orbit positions are distinct. -/
theorem laps_inj (r : Equiv.Perm F) (s : F) (h : twelve r s ≠ s) :
    Function.Injective (laps r s) := by
  change r (r (r (r (r (r (r (r (r (r (r (r s))))))))))) ≠ s at h
  have h01 : s ≠ r s := by
    intro e
    apply h
    simp only [← e]
  have h02 : s ≠ r (r s) := by
    intro e
    apply h
    simp only [← e]
  have h03 : s ≠ r (r (r s)) := by
    intro e
    apply h
    simp only [← e]
  have h04 : s ≠ r (r (r (r s))) := by
    intro e
    apply h
    simp only [← e]
  have h12 : r s ≠ r (r s) := fun e => h01 (r.injective e)
  have h13 : r s ≠ r (r (r s)) := fun e => h02 (r.injective e)
  have h14 : r s ≠ r (r (r (r s))) := fun e => h03 (r.injective e)
  have h23 : r (r s) ≠ r (r (r s)) := fun e => h12 (r.injective e)
  have h24 : r (r s) ≠ r (r (r (r s))) := fun e => h13 (r.injective e)
  have h34 : r (r (r s)) ≠ r (r (r (r s))) := fun e => h23 (r.injective e)
  intro i j e
  rcases labels5 i with rfl|rfl|rfl|rfl|rfl <;>
    rcases labels5 j with rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact (h01 e).elim
  · exact (h02 e).elim
  · exact (h03 e).elim
  · exact (h04 e).elim
  · exact (h01 e.symm).elim
  · rfl
  · exact (h12 e).elim
  · exact (h13 e).elim
  · exact (h14 e).elim
  · exact (h02 e.symm).elim
  · exact (h12 e.symm).elim
  · rfl
  · exact (h23 e).elim
  · exact (h24 e).elim
  · exact (h03 e.symm).elim
  · exact (h13 e.symm).elim
  · exact (h23 e.symm).elim
  · rfl
  · exact (h34 e).elim
  · exact (h04 e.symm).elim
  · exact (h14 e.symm).elim
  · exact (h24 e.symm).elim
  · exact (h34 e.symm).elim
  · rfl

theorem long_cycle (r : Equiv.Perm F) (s : F) (h : twelve r s ≠ s) : Winds r := by
  let p : Equiv.Perm F := Equiv.ofBijective (laps r s)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨laps_inj r s h,rfl⟩)
  have last : r (p 4) = p 0 := by
    obtain ⟨i,hi⟩ := p.surjective (r (p 4))
    rcases labels5 i with rfl|rfl|rfl|rfl|rfl
    · exact hi.symm
    · exact ((by decide : (0 : F) ≠ 4) (p.injective (r.injective
        (show r (p 0) = r (p 4) from hi)))).elim
    · exact ((by decide : (1 : F) ≠ 4) (p.injective (r.injective
        (show r (p 1) = r (p 4) from hi)))).elim
    · exact ((by decide : (2 : F) ≠ 4) (p.injective (r.injective
        (show r (p 2) = r (p 4) from hi)))).elim
    · exact ((by decide : (3 : F) ≠ 4) (p.injective (r.injective
        (show r (p 3) = r (p 4) from hi)))).elim
  refine ⟨p,?_⟩
  intro i
  rcases labels5 i with rfl|rfl|rfl|rfl|rfl <;> first | exact last | rfl

/-- If there is no five-cycle, every orbit period divides twelve.
    Then taking the fifth power twice gives back the original row. -/
theorem fifth_reset (r : Equiv.Perm F) : Winds r ∨ fifth (fifth r) = r := by
  by_cases h : ∃ s, twelve r s ≠ s
  · obtain ⟨s,hs⟩ := h
    exact Or.inl (long_cycle r s hs)
  right
  have hh (s : F) : twelve r s = s := by
    by_contra e
    exact h ⟨s,e⟩
  apply Equiv.ext
  intro s
  change r (twelve r (twelve r s)) = r s
  rw [hh,hh]

end LegendrePairs.Order25.Lines.Orbit
