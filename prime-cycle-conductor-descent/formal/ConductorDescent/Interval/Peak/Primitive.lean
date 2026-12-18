module

public import ConductorDescent.Interval.Peak.Freeze
import Mathlib.Tactic.FinCases

/-!
# Primitive rephasings at the four-cycle endpoint have one height pattern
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

private theorem all_dvd (h : MatchesTriple a ![x,x,0]) (i : Fin 3) :
    (x.natAbs : ℤ) ∣ a i := by
  obtain ⟨z,e,f⟩ := triple_values h
  have val : a i = z ∨ a i = 0 := f (some i)
  rw [Int.natCast_natAbs,abs_dvd]
  rcases val with v|v
  · rw [v]
    rcases e with rfl|rfl <;> simp
  rw [v]
  exact dvd_zero _

private theorem unit (h : MatchesTriple a ![x,x,0]) (e : |x| = 1) : MatchesTriple a ![1,1,0] := by
  rw [abs_eq_max_neg] at e
  rcases (by omega : x = 1 ∨ x = -1) with rfl|rfl
  · exact h
  have neg : ![-1,-1,(0:ℤ)] = -![1,1,0] := by funext i; fin_cases i <;> rfl
  rw [neg] at h
  rcases h with ⟨σ,v|v⟩
  · exact ⟨σ,.inr v⟩
  exact ⟨σ,.inl (by simpa only [Function.comp_def,Pi.neg_def,neg_neg] using v)⟩

theorem one_pattern (pp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (ft : FeitThompson G)
    (pres : PreservesPooledLags (R.letter,S.letter) (R.lift a,S.lift b))
    (pr : ∀ d : ℕ, (∀ i, (d : ℤ) ∣ a i) → (∀ i, (d : ℤ) ∣ b i) → d = 1) :
    MatchesTriple a ![1,1,0] ∧ MatchesTriple b ![1,1,0] := by
  have nz : ¬ ((∀ i, (2 : ℤ) ∣ a i) ∧ (∀ i, (2 : ℤ) ∣ b i)) :=
    fun h => (by decide : 2 ≠ (1:ℕ)) (pr 2 h.1 h.2)
  obtain ⟨l,r⟩ := parity_two pp lo n ft (R.lifting a) (S.lifting b) nz pres
  obtain ⟨⟨x,_,f⟩,⟨y,_,g⟩⟩ := two_levels pp lo n l r (Slots.divisible pp pres)
  have eq := common pp lo n ft pres l f g
  have same : x.natAbs = y.natAbs := by
    apply Nat.cast_injective (R := ℤ)
    simpa only [Int.natCast_natAbs] using eq
  have one := pr x.natAbs (all_dvd f) (same.symm ▸ all_dvd g)
  have e : |x| = 1 := by rw [← Int.natCast_natAbs,one]; rfl
  exact ⟨unit f e,unit g (eq.symm.trans e)⟩

end Balanced

/-- Both rows move exactly two full cycles together. The signs are allowed
to differ, and the starting rows need not form a Legendre pair. -/
theorem primitive (pp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (ft : FeitThompson G) {P : OrderedRows G}
    {U : SiteHeights G} {a b : Fin 3 → ℤ}
    (l : CycleHeights p P.1 U.1 a) (r : CycleHeights p P.2 U.2 b)
    (pr : ∀ d : ℕ, (∀ i, (d : ℤ) ∣ a i) → (∀ i, (d : ℤ) ∣ b i) → d = 1)
    (pres : PreservesPooledLags P U) :
    MatchesTriple a ![1,1,0] ∧ MatchesTriple b ![1,1,0] := by
  obtain ⟨R,al,ah⟩ := Slots.of_heights l
  obtain ⟨S,bl,bh⟩ := Slots.of_heights r
  have hp : (R.letter,S.letter) = P := Prod.ext al bl
  have hu : (R.lift a,S.lift b) = U := Prod.ext ah bh
  rw [← hp] at pres
  rw [← hu] at pres
  exact Balanced.one_pattern pp lo n ft pres pr

end ConductorDescent.Interval.Peak
