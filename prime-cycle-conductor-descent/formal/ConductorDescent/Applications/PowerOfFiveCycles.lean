module

public import ConductorDescent.Applications.LengthCycles
public import ConductorDescent.Statements.Cycles
import ConductorDescent.Applications.ProjectedEnergy

/-!
# Common powers preserving pentagon partitions

At a power coprime to five every completed pentagon and every
corrected pentagon still has sum zero.
-/

public section

namespace ConductorDescent

open Boundary

variable {G : Type*} [Fintype G] {k u : ℕ} {A B : G → ℂ}

theorem powered_principal (h : LengthCycles k (· = 5) (rowBag (completedRow A)))
    (hu : u.Coprime 5) : rowSum (fun i => A i ^ u) = -1 := by
  have hs := h.powered (u := u) (fun _ _ _ he => he ▸ hu)
  rw [rowBag, Multiset.map_map] at hs
  change (∑ i, completedRow A i ^ u) = 0 at hs
  rw [Fintype.sum_option] at hs
  change 1 ^ u + rowSum (fun i => A i ^ u) = 0 at hs
  rw [one_pow] at hs
  exact eq_neg_of_add_eq_zero_right hs

/-- A root-alphabet pair after power projection. -/
theorem projected_pair [Group G] {m : ℕ}
    (hu : u.Coprime 5)
    (hA : IsRow m (fun i => A i ^ u)) (hB : IsRow m (fun i => B i ^ u))
    (ha : LengthCycles k (· = 5) (rowBag (completedRow A)))
    (hb : LengthCycles k (· = 5) (rowBag (completedRow B)))
    (hc : ∀ t : G, t ≠ 1 → LengthCycles k (· = 5) (rowBag (correctedList A B t))) :
    (fun i => A i ^ u, fun i => B i ^ u) ∈ normalizedPairs m G := by
  refine ⟨⟨hA, hB, fun t ht => ?_⟩, powered_principal ha hu, powered_principal hb hu⟩
  have hs := (hc t ht).powered (u := u) (fun _ _ _ he => he ▸ hu)
  rw [powered_lag] at hs
  exact eq_neg_of_add_eq_zero_left hs

end ConductorDescent
