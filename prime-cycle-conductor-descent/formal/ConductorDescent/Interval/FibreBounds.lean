module

public import ConductorDescent.Interval.FibreCuts
public import ConductorDescent.Interval.SubgroupCuts

/-!
# The joint second moment of two quotient profiles
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u v

open Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Group G] [Fintype G]
  {H : Type v} [Group H] [Fintype H] {S T : Finset G}

theorem profile_squares (n : Fintype.card G = 4 * p - 1)
    (a : S.card = 2 * p) (b : T.card = 2 * p)
    (dvd : ∀ t, p ∣ cross S t + cross T t) (π : G →* H) :
    (∑ y, population π S y ^ 2) + (∑ y, population π T y ^ 2) =
      population π univ 1 * (2 * p) + 2 * p := by
  let K := univ.filter (fun t => π t = 1)
  have closed (t) (ht : t ∈ K) : t ^ 2 ∈ K := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [map_pow, (mem_filter.mp ht).2, one_pow]
  have total := subgroup_total n a b dvd K (by simp [K]) closed
  rw [sum_add_distrib] at total
  have e := kernel_cuts π S
  have f := kernel_cuts π T
  rw [a] at e
  rw [b] at f
  unfold population at *
  unfold K at total
  omega

end ConductorDescent.Interval
