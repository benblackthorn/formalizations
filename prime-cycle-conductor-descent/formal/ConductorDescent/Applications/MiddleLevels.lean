module

public import ConductorDescent.Applications.BandSpans
public import ConductorDescent.Applications.RefinementIdentities

/-!
# Four consecutive height positions

Distinguish the parity containing the lower middle level.
Squared differences of its indicator detect odd displacements.
The second displacement consists of just two products.
-/

public section

namespace ConductorDescent.MiddleMasks

open Motion Crossings HeightFactors

/-- Indicator of the class containing the lower middle height. -/
@[expose]
def classOne (U : Heights) (a : ℤ) : ResidueWord :=
  level U (a + 1) + level U (a + 3)

/-- Indicator of the complementary class. -/
@[expose]
def classTwo (U : Heights) (a : ℤ) : ResidueWord :=
  level U (a + 2) + level U a

/-- The two products at displacement two. -/
@[expose]
def second (U : Heights) (a : ℤ) : ResidueWord :=
  cross (level U (a + 2)) (level U a) + cross (level U (a + 3)) (level U (a + 1))

variable {U V : Heights} {a b : ℤ}

theorem four (h : Band U a 3) (i : CyclicTime 29) :
    U i = a ∨ U i = a + 1 ∨ U i = a + 2 ∨ U i = a + 3 := by
  have := h.limits i
  omega

theorem classes (h : Band U a 3) : classOne U a + classTwo U a = fun _ => 1 := by
  funext i
  simp only [classOne, classTwo, Pi.add_apply, level]
  rcases four h i with he | he | he | he <;> split_ifs <;> first | omega | decide

private theorem dist (h : Band U a 3) (t i : CyclicTime 29) :
    (classOne U a i - classOne U a (i * t)) ^ 2 =
      Refinement.bit (difference U t i) := by
  have mask (j) : classOne U a j =
      if (U j - a) % 2 = 1 then 1 else 0 := by
    have := h.limits j
    simp only [classOne, Pi.add_apply, level]
    split_ifs <;> first | omega | decide
  by_cases he : (U i - U (i * t)) % 2 = 1 <;>
    simp [mask, Refinement.bit, Refinement.low, difference, he] <;>
    split_ifs <;> first | omega | decide

theorem flat (h : Band U a 3) (g : Band V b 3) (hc : Counts 0 U V) :
    Refinement.Flat (classOne U a) (classOne V b) := by
  apply Refinement.flat_of_distances
  intro t
  simp only [dist h, dist g]
  exact lag_sum hc t Refinement.bit (by decide)

private theorem two (h : Band U a 3) (t : CyclicTime 29) :
    second U a t = ∑ i, if difference U t i = 2 then 1 else 0 := by
  rw [second, Pi.add_apply, cross, cross, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h.limits i
  have := h.limits (i * t)
  by_cases he : U i - U (i * t) = 2 <;>
    simp [level, difference, he] <;>
    split_ifs <;> first | omega | decide

theorem pooled (h : Band U a 3) (g : Band V b 3) (hc : Counts 0 U V) :
    second U a + second V b = 0 := by
  funext t
  rw [Pi.add_apply, two h, two g]
  exact lag_sum hc t (fun d => if d = 2 then 1 else 0) (by decide)

end ConductorDescent.MiddleMasks
