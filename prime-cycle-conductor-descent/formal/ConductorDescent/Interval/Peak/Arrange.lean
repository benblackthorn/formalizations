module

public import ConductorDescent.Interval.Peak.Multiplicity
import Mathlib.Tactic.FinCases

/-!
# Ordering the two odd heights for counting block differences
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Balanced

variable {a b : Fin 3 → ℤ} {x y z : ℤ}

/-- Order the odd heights and make the even one nonnegative by a common sign choice. -/
structure Normal (a : Fin 3 → ℤ) (x y z : ℤ) : Prop where
  ordered : x ≤ y
  nonneg : 0 ≤ z
  first : Odd x
  second : Odd y
  third : Even z
  fits : MatchesTriple a ![x,y,z]

private theorem flip (f : MatchesTriple a ![x,y,z]) : MatchesTriple a ![-x,-y,-z] := by
  have eq : ![-x,-y,-z] = -![x,y,z] := by funext i; fin_cases i <;> rfl
  rw [eq]
  rcases f with ⟨σ,h|h⟩
  · exact ⟨σ,.inr (by simpa only [Function.comp_def,Pi.neg_def,neg_neg] using h)⟩
  · exact ⟨σ,.inl h⟩

theorem exchange (f : MatchesTriple a ![x,y,z]) : MatchesTriple a ![y,x,z] := by
  have eq : ![x,y,z] = ![y,x,z] ∘ (Equiv.swap (0 : Fin 3) 1) := by
    funext i; fin_cases i <;> rfl
  rw [eq] at f
  obtain ⟨σ,h⟩ := f
  exact ⟨σ.trans (Equiv.swap 0 1),h⟩

private theorem orient (f : MatchesTriple a ![x,y,z])
    (l : Odd x) (r : Odd y) (e : Even z) (nn : 0 ≤ z) : ∃ i j k, Normal a i j k := by
  rcases le_total x y with h|h
  · exact ⟨x,y,z,h,nn,l,r,e,f⟩
  exact ⟨y,x,z,h,nn,r,l,e,exchange f⟩

private theorem arrange (f : MatchesTriple a ![x,y,z])
    (l : Odd x) (r : Odd y) (e : ¬ Odd z) : ∃ i j k, Normal a i j k := by
  have ev := Int.not_odd_iff_even.mp e
  rcases le_total 0 z with h|h
  · exact orient f l r ev h
  exact orient (flip f) (odd_neg.mpr l) (odd_neg.mpr r) ev.neg (by omega)

theorem normal (h : Two a) : ∃ x y z, Normal a x y z := by
  rw [Two,oddSites,card_filter,Fin.sum_univ_three] at h
  by_cases u : Odd (a 0) <;> by_cases v : Odd (a 1) <;> by_cases w : Odd (a 2) <;>
    simp [u,v,w] at h
  · exact arrange ⟨Equiv.refl _,.inl (by funext i; fin_cases i <;> rfl)⟩ u v w
  · exact arrange ⟨Equiv.swap 1 2,.inl (by funext i; fin_cases i <;> rfl)⟩ u w v
  · exact arrange ⟨Equiv.swap 0 2,.inl (by funext i; fin_cases i <;> rfl)⟩ w v u

end Balanced

end ConductorDescent.Interval.Peak
