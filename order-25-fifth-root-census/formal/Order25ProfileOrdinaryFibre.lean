module

public import Order25ProfileStabilizer
public import Order25FifthProfileLaw
public import Mathlib.SetTheory.Cardinal.Finite
import Order25LinesReach
import Order25FourIncidence
import Mathlib.Logic.Equiv.Basic

/-! Express the number of ordinary classes in a profile fibre by a local fixed-point average.
-/

public section
noncomputable section
namespace LegendrePairs.Order25.Lines.Orbit.Pointed

open Order25.RowIncidence.Geometry (Labels read)
open Order25.RowIncidence.Geometry.Offsets (Space)
open LegendrePairs.Order25.FifthCensus.ProfileData (Offsets raw panel)
open scoped Classical
attribute [local instance] offsetFinite

/-- Fixed physical profile, all offsets, ordinary panel equivalence only. -/
abbrev OrdinaryFibre (π : Profile) := Quot (fun D E : Offsets =>
  LegendrePairs.Order25.FifthCensus.ordinary (panel π D) (panel π E))

theorem code_physical (L : Labels) (D E : Offsets) :
    code L (project (read L) (raw D)) = code L (project (read L) (raw E)) ↔
      LegendrePairs.Order25.FifthCensus.ordinary
        (panel (read L) D) (panel (read L) E) := by
  rw [Subtype.ext_iff,code_project,code_project,same]
  exact (reach_iff ⟨read L,raw D⟩ ⟨read L,raw E⟩).symm.trans
    ((ordinary_iff_reach _ _).symm.trans
      (LegendrePairs.Order25.FifthCensus.ProfileData.classes (read L) (read L) D E).symm)

private def classifyAt (L : Labels) : OrdinaryFibre (read L) → ClassImage L :=
  Quot.lift (fun D => code L (project (read L) (raw D)))
    (fun D E h => (code_physical L D E).mpr h)

/-- Equality of codes is actual ordinary equivalence of the original panels.
All offsets occur: raw transposes the indexing, not the panel. -/
def quotientEquiv (L : Labels) : OrdinaryFibre (read L) ≃ ClassImage L := by
  apply Equiv.ofBijective (classifyAt L)
  constructor
  · intro x y
    obtain ⟨D,rfl⟩ := Quot.exists_rep x
    obtain ⟨E,rfl⟩ := Quot.exists_rep y
    intro h
    exact Quot.sound ((code_physical L D E).mp h)
  · intro c
    obtain ⟨z,rfl⟩ := code_onto L c
    obtain ⟨X,hX⟩ := project_onto (read L) z
    refine ⟨Quot.mk _ (fun s k => X k s),?_⟩
    change code L (project (read L) X) = code L z
    rw [hX]

private theorem step_mass (L : Labels) (a : Stabilizer L) :
    FourByFour.fixed (step L) a = mass a.val L := by
  have hf : FourByFour.fixed (step L) a =
      Fintype.card {z : Space L // step L a z = z} := by
    unfold FourByFour.fixed
    rw [Fintype.card_subtype,← Finset.sum_filter]; simp
  rw [hf,mass_nat,Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (step_fixed_iff L a))

/-- The denominator is the stabilizer of L itself, not the full actor group.
No global census, prescribed fixed count or transposition is used. -/
theorem local_average (L : Labels) :
    (∑ a : Stabilizer L, mass a.val L) =
      Nat.card (Stabilizer L) * Nat.card (OrdinaryFibre (read L)) := by
  let : Fintype (ClassImage L) := Fintype.ofSurjective (code L) (code_onto L)
  have h := FourByFour.fibre_average (step L) (code L)
    (code_onto L) (code_same L) (step_right L)
  rw [Nat.card_congr (quotientEquiv L),Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  simpa only [step_mass] using h

/-- The same identity with a verified, bijective list of physical stabilizers. -/
theorem local_average_indexed (L : Labels) {m : ℕ} (e : Stabilizer L ≃ Fin m) :
    (∑ i : Fin m, mass (e.symm i).val L) = m * Nat.card (OrdinaryFibre (read L)) := by
  have h := local_average L
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fin] at h
  exact (Equiv.sum_comp e.symm (fun a : Stabilizer L => mass a.val L)).trans h

end LegendrePairs.Order25.Lines.Orbit.Pointed
end
