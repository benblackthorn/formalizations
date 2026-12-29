module

public import RFT41OrdinarySlide

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

/-- Product of the unit interval with the given space. -/
noncomputable abbrev cyl (X : TopCat.{u}) : TopCat.{u} := TopCat.of (unitInterval × X)

/-- Map of cylinders acting only on the space coordinate. -/
noncomputable abbrev cylMap (f : X ⟶ Y) : cyl X ⟶ cyl Y :=
  TopCat.ofHom (⟨fun p => (p.1, f p.2),
    continuous_fst.prodMk (f.hom.continuous.comp continuous_snd)⟩ :
      ContinuousMap (unitInterval × X) (unitInterval × Y))

/-- Inclusion of the slice at the chosen time in the cylinder. -/
noncomputable abbrev side (X : TopCat.{u}) (t : unitInterval) : X ⟶ cyl X :=
  TopCat.ofHom (⟨fun x => (t, x), continuous_const.prodMk continuous_id⟩ :
    ContinuousMap X (unitInterval × X))

theorem cyl_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    cylMap (f ≫ g) = cylMap f ≫ cylMap g := by
  exact TopCat.ext fun x => rfl

theorem side_comp (f : X ⟶ Y) (t : unitInterval) :
    f ≫ side Y t = side X t ≫ cylMap f := by
  exact TopCat.ext fun x => rfl

/-- Difference of the chain maps at times one and zero. -/
noncomputable abbrev ends (X : TopCat.{u}) (n : ℕ) : cq X n →ₗ[ℚ] cq (cyl X) n :=
  act (side X 1) n - act (side X 0) n

theorem ends_read (n : ℕ) (x : cq X n) :
    ends X n x = act (side X 1) n x - act (side X 0) n x := rfl

theorem ends_act (n : ℕ) (f : X ⟶ Y) (x : cq X n) :
    ends Y n (act f n x) = act (cylMap f) n (ends X n x) := by
  rw [ends_read, ends_read, map_sub, ← act_comp, ← act_comp, side_comp, side_comp,
    act_comp, act_comp]

theorem bd_ends (n : ℕ) (x : cq X (n + 1)) :
    bd (cyl X) n (ends X (n + 1) x) = ends X n (bd X n x) := by
  rw [ends_read, ends_read, map_sub, bd_act, bd_act]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
