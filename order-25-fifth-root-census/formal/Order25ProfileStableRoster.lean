module

public import Order25Profile00001Ordinary
import Mathlib.Data.Fintype.Perm

/-! Index the profile stabilizer by an exhaustive list of distinct substitutions. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
open GapPair renaming NZ → NonzeroClock

open ProfileData (pull aligned)
open LegendrePairs.Order25.Lines.Orbit (Gamma Stable palette)
open LegendrePairs.Order25.Lines.Orbit.Pointed (Stabilizer)
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Enumerate original row permutations within exactly one original key sector. -/
@[expose] def stableSectorAt (p : Fin 10) (a : NonzeroClock) (b : F) : Finset (Equiv.Perm F) :=
  (permsOfFinset (Finset.univ : Finset F)).filter
    (fun r => computedPull (r,a,b) (printedInput p) = printedInput p)

/-- Collect the listed row permutations whose fibre map has slope a and offset b. -/
@[expose] def rosterSectorAt {m : ℕ} (actors : Fin m → Gamma)
    (a : NonzeroClock) (b : F) : Finset (Equiv.Perm F) :=
  ((Finset.univ : Finset (Fin m)).filter
    (fun i => (actors i).2.1=a ∧ (actors i).2.2=b)).image (fun i => (actors i).1)

/-- Each affine fibre map has exactly the listed row permutations preserving the profile. -/
@[expose] def ExactSectors {m : ℕ} (p : Fin 10) (actors : Fin m → Gamma) : Prop :=
  ∀ a : NonzeroClock, ∀ b : F, stableSectorAt p a b = rosterSectorAt actors a b

theorem stableSectorAt_iff (p : Fin 10) (r : Equiv.Perm F) (a : NonzeroClock) (b : F) :
    r ∈ stableSectorAt p a b ↔ Stable (r,a,b) (palette (printedProfile p)) := by
  have hr : r ∈ permsOfFinset (Finset.univ : Finset F) := by
    simp [mem_perms_of_finset_iff]
  rw [stableSectorAt,Finset.mem_filter,printedStable_iff]
  exact ⟨fun x => x.2, fun x => ⟨hr,x⟩⟩

theorem rosterSectorAt_iff {m : ℕ} (actors : Fin m → Gamma)
    (r : Equiv.Perm F) (a : NonzeroClock) (b : F) :
    r ∈ rosterSectorAt actors a b ↔ ∃ i, actors i = (r,a,b) := by
  rw [rosterSectorAt,Finset.mem_image]
  constructor
  · rintro ⟨i,h,hrow⟩
    have hk := (Finset.mem_filter.mp h).2
    exact ⟨i,Prod.ext hrow (Prod.ext hk.1 hk.2)⟩
  · rintro ⟨i,h⟩
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,congrArg Prod.fst h⟩
    rw [h]
    exact ⟨rfl,rfl⟩

theorem exact_actor_roster {m : ℕ} (p : Fin 10) (actors : Fin m → Gamma)
    (h : ExactSectors p actors) (g : Gamma) :
    Stable g (palette (printedProfile p)) ↔ ∃ i, actors i = g := by
  rcases g with ⟨r,a,b⟩
  rw [← stableSectorAt_iff,h a b,rosterSectorAt_iff]

/-- The exhaustive list of distinct substitutions gives a bijection between the stabilizer and
the list indices. -/
def stableEquivOfRoster {m : ℕ} (p : Fin 10) (actors : Fin m → Gamma)
    (hi : Function.Injective actors)
    (h : ∀ g, Stable g (palette (printedProfile p)) ↔ ∃ i, actors i=g) :
    Stabilizer (palette (printedProfile p)) ≃ Fin m := by
  let toS (i : Fin m) : Stabilizer (palette (printedProfile p)) :=
    ⟨actors i,(h (actors i)).mpr ⟨i,rfl⟩⟩
  refine (Equiv.ofBijective toS ⟨?_,?_⟩).symm
  · intro i j e
    exact hi (congrArg Subtype.val e)
  · intro g
    obtain ⟨i,e⟩ := (h g.val).mp g.property
    exact ⟨i,Subtype.ext e⟩

theorem stableEquivOfRoster_actor {m : ℕ} (p : Fin 10) (actors : Fin m → Gamma)
    (hi : Function.Injective actors)
    (h : ∀ g, Stable g (palette (printedProfile p)) ↔ ∃ i, actors i=g) (i : Fin m) :
    ((stableEquivOfRoster p actors hi h).symm i).val = actors i := by rfl

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
