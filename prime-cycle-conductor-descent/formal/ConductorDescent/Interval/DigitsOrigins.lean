module

public import ConductorDescent.Interval.DigitsDiagram
public import ConductorDescent.Interval.DigitsTranslate

/-!
# Beginning a table at a minimum

Choose a least population of the marked grade. If these
three populations coincide, use an unmarked grade instead.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {a b : G → Fin 49}
  {π : G →* Nine.Three} {p : Shape} {ε : Bool}

/-- A preferred first fibre, oriented by the marked grade and a second choice. -/
@[expose]
def Begins (D : Strip) (i : Fin 7) : Prop :=
  (∀ y, D 1 0 ≤ D y 0) ∧ ((∀ y, D y 0 = D 1 0) → ∀ y, D 1 i ≤ D y i)

theorem rebase_table (π : G →* Nine.Three) (a : G → Fin 49) (u : G)
    (y : Nine.Three) (i : Fin 7) :
    table π (grade ∘ rebase a u) y i = table π (grade ∘ a) (π u * y) i := by
  simp only [table, population, card_filter]
  refine sum_equiv (Equiv.mulLeft u) (fun x => ?_) ?_
  · simp only [sites, mem_filter, mem_univ, true_and]
    rfl
  intro x _
  simp [map_mul]

theorem origins (onto : Function.Surjective π) (a : G → Fin 49) (i : Fin 7) :
    ∃ u : G, Begins (table π (grade ∘ rebase a u)) i := by
  let D := table π (grade ∘ a)
  by_cases eq : ∀ y, D y 0 = D 1 0
  · obtain ⟨y, _, low⟩ := exists_min_image univ (fun z => D z i) univ_nonempty
    obtain ⟨u, rfl⟩ := onto y
    refine ⟨u, ?_⟩
    simp only [Begins, rebase_table, mul_one]
    exact ⟨fun z => le_of_eq ((eq (π u)).trans (eq _).symm), fun _ z => low _ (mem_univ _)⟩
  obtain ⟨y, _, low⟩ := exists_min_image univ (fun z => D z 0) univ_nonempty
  obtain ⟨u, rfl⟩ := onto y
  refine ⟨u, ?_⟩
  simp only [Begins, rebase_table, mul_one]
  refine ⟨fun z => low _ (mem_univ _), fun same => False.elim (eq (fun z => ?_))⟩
  have step (v) : D v 0 = D (π u) 0 := by simpa [D] using same ((π u)⁻¹ * v)
  exact (step z).trans (step 1).symm

theorem Oriented.rebased (h : Oriented a b p ε) (onto : Function.Surjective π) :
    ∃ c d, Oriented c d p ε ∧ Begins (table π (grade ∘ c)) p.1.2.1 ∧
      Begins (table (view π ε) (grade ∘ d)) p.2.2.1 := by
  obtain ⟨u, l⟩ := origins onto a p.1.2.1
  obtain ⟨v, r⟩ := origins (view_onto onto ε) b p.2.2.1
  exact ⟨_, _, h.rebase u v, l, r⟩

end ConductorDescent.Interval.Digits
