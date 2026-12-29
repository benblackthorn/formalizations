module

public import RFSVKoszulCoordinates
public import RFSVKoszulOperators
import Mathlib.Tactic.Abel

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- One homotopy creates the next, longer wedge. The error in representing
h by a combination of the equations is allowed to belong to the old ideal. -/
theorem prefix_cycle (f : M →ₗ[R] R) {I : Ideal R} {h : R}
    (hh : h ∈ LinearMap.range f ⊔ I) {z : ExteriorAlgebra R M}
    (hz : Invisible I (delta f z)) :
    ∃ a : M, Invisible I (h • z - delta f (ExteriorAlgebra.ι R a * z)) ∧
      Invisible (Ideal.span {h} ⊔ I) (delta f (ExteriorAlgebra.ι R a * z)) := by
  obtain ⟨u, hu, r, hr, he⟩ := Submodule.mem_sup.mp hh
  obtain ⟨a, ha⟩ := hu
  have hw : Invisible I (h • z - delta f (ExteriorAlgebra.ι R a * z)) := by
    have hid : h • z - delta f (ExteriorAlgebra.ι R a * z) =
        r • z + ExteriorAlgebra.ι R a * delta f z := by
      rw [← he, ← ha, add_smul, delta_homotopy]
      abel
    rw [hid]
    exact (Invisible.scalar hr z).add (hz.map (LinearMap.mulLeft R (ExteriorAlgebra.ι R a)))
  refine ⟨a, hw, ?_⟩
  have h0 : h ∈ Ideal.span {h} ⊔ I :=
    (le_sup_left : Ideal.span {h} ≤ Ideal.span {h} ⊔ I) (Ideal.subset_span (by rfl))
  simpa only [sub_sub_cancel] using (Invisible.scalar h0 z).sub (hw.mono le_sup_right)

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul
