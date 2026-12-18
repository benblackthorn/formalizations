module

public import ConductorDescent.Interval.Peak.TwoLevels
public import ConductorDescent.Interval.ParityTwo
import ConductorDescent.Interval.Laurent
import Mathlib.Tactic.FinCases

/-!
# Separate magnitudes would permit freezing either row
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

open Boundary

namespace Balanced

variable {a b : Fin 3 → ℤ} {x y : ℤ}
  {R S : Slots p (Fin 3) G}

theorem triple_values (h : MatchesTriple a ![x,x,0]) :
    ∃ z : ℤ, (z = x ∨ z = -x) ∧ ∀ i : Idx, i.elim 0 a = z ∨ i.elim 0 a = 0 := by
  have hits (i : Fin 3) : ![x,x,0] i = x ∨ ![x,x,0] i = 0 := by
    fin_cases i <;> simp
  rcases h with ⟨σ,rfl|rfl⟩
  · refine ⟨x,.inl rfl,?_⟩
    rintro (_|i)
    · exact .inr rfl
    exact hits _
  refine ⟨-x,.inr rfl,?_⟩
  rintro (_|i)
  · exact .inr rfl
  simp only [Option.elim_some,Pi.neg_apply,Function.comp_apply,neg_inj,neg_eq_zero]
  exact hits _

omit [Group G] [Fintype G] in
theorem size_gap (R : Slots p (Fin 3) G) (h : MatchesTriple a ![x,x,0]) (s t : G) :
    R.lift a s - R.lift a t = 0 ∨ |R.lift a s - R.lift a t| = |x| := by
  obtain ⟨z,e,f⟩ := triple_values h
  have := f (R.slot s)
  have := f (R.slot t)
  simp only [Slots.lift,abs_eq_max_neg]
  omega

private theorem freeze
    (pres : PreservesPooledLags (R.letter,S.letter) (R.lift a,S.lift b))
    (f : MatchesTriple a ![x,x,0]) (g : MatchesTriple b ![y,y,0]) (ne : |x| ≠ |y|) :
    PreservesPooledLags (R.letter,S.letter) (R.lift a,S.lift 0) := by
  let keep (e : ℤ) := if |e| = |x| then e else 0
  apply preserves_regroup pres
  intro t _
  have eq (i : Option G ⊕ Option G) :
      heightDifference (R.lift a,S.lift 0) t i =
      keep (heightDifference (R.lift a,S.lift b) t i) := by
    rcases i with (_|s)|(_|s)
    · simp [heightDifference,keep]
    · change R.lift a s - R.lift a (s*t) = keep _
      rcases size_gap R f s (s*t) with val|abs
      · simp [heightDifference,keep,val]
      simp [heightDifference,keep,abs]
    · simp [heightDifference,keep]
    have clear : S.lift 0 = 0 := by
      funext i
      unfold Slots.lift
      cases S.slot i <;> rfl
    rcases size_gap S g s (s*t) with val|abs
    · simp [heightDifference,keep,val,clear]
    simp [heightDifference,keep,abs,ne.symm,clear]
  intro i j h
  rw [eq,eq,h]

theorem common (pp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (ft : FeitThompson G)
    (pres : PreservesPooledLags (R.letter,S.letter) (R.lift a,S.lift b))
    (l : Two a) (f : MatchesTriple a ![x,x,0]) (g : MatchesTriple b ![y,y,0]) : |x| = |y| := by
  by_contra ne
  have nz : ¬ ((∀ i, (2 : ℤ) ∣ a i) ∧ (∀ i : Fin 3, (2 : ℤ) ∣ (0 : Fin 3 → ℤ) i)) := by
    intro e
    have pos : 0 < (oddSites a).card := by
      rw [show (oddSites a).card = 2 from l]
      decide
    obtain ⟨i, hi⟩ := card_pos.mp pos
    exact Int.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (e.1 i)) (mem_filter.mp hi).2
  have t := parity_two pp lo n ft (R.lifting a) (S.lifting 0) nz (freeze pres f g ne)
  have zero : (oddSites (0 : Fin 3 → ℤ)).card = 0 := by simp [oddSites]
  exact (by omega : (0:ℕ) ≠ 2) (zero.symm.trans t.2)

end Balanced

end ConductorDescent.Interval.Peak
