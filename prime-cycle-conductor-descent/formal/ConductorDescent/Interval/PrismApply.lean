module

public import ConductorDescent.Interval.PrismProfiles
public import ConductorDescent.Interval.PrismBuilt
public import ConductorDescent.Interval.ThirdSpecial

/-!
# Reduction to the fourteen mixed tests

The binary cuts provide the quotient. Recentring the two
rows puts the populations in the checked list. The first
spectrum transfer now suffices for the mixed case.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

private theorem required {A B : Grid} {D E : Strip}
    (h : Diagram A B D E mixed) (odd : ¬ 2 ∣ D 1 1) :
    reject (triple D 0 1) (triple E 0 1) ≠ true := by
  have l := even_mem h.left (n := 2) (by decide) (by decide)
  have r := even_mem h.right (n := 1) (by decide) (by decide)
  have e := bounded (i := 1) h.left (by decide) (.inr ⟨1,odd⟩)
  have test := necessary h (by unfold Sparse; decide) (by unfold Sparse; decide)
    0 (Or.inl rfl) e
  intro all
  have q := List.all_eq_true.mp (List.all_eq_true.mp all _ l) _ r
  simp [test] at q

theorem possible {G : Type u} [Group G] [Fintype G] (n : Fintype.card G = 27)
    (h : Third.Occurs G mixed) :
    ∃ p ∈ profiles, reject p.1 p.2 ≠ true := by
  obtain ⟨a,b,ε,d⟩ := h
  have bin : Third.Binary mixed := by unfold Third.Binary Only; decide
  obtain ⟨π,onto,sz⟩ := bin.mixed d n (by decide) (by decide)
  obtain ⟨c,f,z,s,e⟩ := Third.retained d n (by decide) (by decide) onto sz
  obtain ⟨m,k⟩ := listed (D := table π (grade ∘ c))
    (E := table (view π ε) (grade ∘ f)) rfl rfl s e
  exact ⟨_,m,required (z.diagram n onto) k⟩

end ConductorDescent.Interval.Prism
