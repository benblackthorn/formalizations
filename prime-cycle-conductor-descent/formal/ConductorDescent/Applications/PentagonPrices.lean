module

public import ConductorDescent.Applications.PentagonChildren
import Mathlib.Tactic.Ring

/-!
# The linear constraint on either child

With the half-turn test, the zero-colour total is halved
at resolution eight. The sum of the first and fourth colours
is the parent first colour. At earlier resolutions the two
deviations cancel.
-/

public section

namespace ConductorDescent.Pentagon.Count

open Grid


variable {s : Stage} {x j : ℕ}

private theorem late (hx : s.Admits x) (hj : j < s.k) (b : Bool)
    (ht : s.turn = true) (hk : s.k = 4) :
    ∑ a ∈ Finset.range 5, s.projection x j a b * colour s a = goal s (s.source x) j := by
  have h₀ := hx.half ht j hj 0 (by decide) (!b)
  have h₁ := hx.half ht j hj 1 (by decide) (!b)
  simp [hk] at h₀ h₁
  rw [five, goal, ite_eq_left ht, ite_eq_left hk, ← projected_add hx hj (by decide : 0 < 5) b,
    ← projected_add hx hj (by decide : 1 < 5) b, h₀, h₁]
  simp [colour, ht, hk]
  ring

private theorem early (hx : s.Admits x) (hj : j < s.k) (b : Bool)
    (ht : s.turn = true) (hk : s.k ≠ 4)
    (hd : total (child s x b j) s.alphabet = 12/s.k) :
    ∑ a ∈ Finset.range 5, s.projection x j a b * colour s a = goal s (s.source x) j := by
  have h₁ := hx.half ht j hj 1 (by decide) b
  have h₂ := hx.half ht j hj 2 (by decide) b
  have hu : ∑ a ∈ Finset.range 5, s.projection x j a b = 12/s.k := by
    simp only [projection_eq, projected_total]
    exact hd
  have hke : (s.k == 4) = false := by simp [hk]
  simp [hke] at h₁ h₂
  rw [five] at hu
  rw [five, goal, ite_eq_left ht, ite_eq_right hk,
    congrArg (fun n => (12/s.k+1)*n) hu.symm]
  simp [colour, ht, hk, h₁, h₂]
  ring

theorem value (hx : s.Admits x) (hj : j < s.k) (b : Bool)
    (hd : total (s.count (s.source x) j) s.alphabet = 2*(12/s.k)) :
    cost (weight s) (fun d : Fin s.alphabet => child s x b j d) =
      target s (s.source x) j := by
  have hu := child_size hx hj b hd
  unfold weight
  rw [Stage.alphabet, cost_eq, target]
  have hg : ∑ a ∈ Finset.range 5, projected s.q (child s x b j) a * colour s a =
      goal s (s.source x) j := by
    simp only [← projection_eq]
    by_cases ht : s.turn = true
    · by_cases hk : s.k = 4
      · exact late hx hj b ht hk
      exact early hx hj b ht hk hu
    simp [colour, goal, ht]
  rw [hg]
  exact congrArg (· + _) hu

end ConductorDescent.Pentagon.Count
