module

public import ConductorDescent.Statements.Nineteen
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Passing the obstruction at nineteen to arbitrary groups

A simultaneous reindexing of the two rows by a group isomorphism
just permutes the lag equations. In prime order there is only
one time group up to isomorphism.
-/

public section

namespace ConductorDescent.Interval

universe u v

variable {k p : ℕ} {G : Type u} [Group G] [Fintype G] {H : Type v} [Group H] [Fintype H]

theorem pull_pair (e : H ≃* G) {A B : G → ℂ} (pair : (A,B) ∈ legendrePairs k G) :
    (A ∘ e,B ∘ e) ∈ legendrePairs k H := by
  refine ⟨fun x => pair.1 (e x),fun x => pair.2.1 (e x),?_⟩
  intro t nt
  have ne : e t ≠ 1 := fun eq => nt (e.injective (eq.trans e.map_one.symm))
  have lag (X : G → ℂ) : autocorrelation (X ∘ e) t = autocorrelation X (e t) := by
    refine Eq.trans ?_ (e.toEquiv.sum_comp fun x => X x * star (X (x * e t)))
    simp only [autocorrelation,Function.comp_apply,map_mul]
    rfl
  exact (congrArg₂ (· + ·) (lag A) (lag B)).trans (pair.2.2 _ ne)

/-- A cyclic exclusion applies to every group of the same prime order. -/
theorem prime_time_empty [NeZero p] (hp : p.Prime) (n : Fintype.card G = p)
    (no : legendrePairs k (CyclicTime p) = ∅) : legendrePairs k G = ∅ := by
  let : Fact p.Prime := ⟨hp⟩
  let e : CyclicTime p ≃* G := mulEquivOfPrimeCardEq (p := p)
    (by simp [CyclicTime]) (by rw [Nat.card_eq_fintype_card,n])
  apply Set.eq_empty_of_forall_notMem
  rintro ⟨A,B⟩ pair
  have h := pull_pair e pair
  rw [no] at h
  exact Set.notMem_empty _ h

theorem nineteen_empty (no : NoPairAtNineteen) (ko : Odd k) (least : 5 = k.minFac)
    (n : Fintype.card G = 19) : legendrePairs k G = ∅ := by
  have three : ¬ 3 ∣ k := by
    intro dv
    have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) dv
    omega
  exact prime_time_empty (by decide) n (no k ko.pos ko three)

end ConductorDescent.Interval
