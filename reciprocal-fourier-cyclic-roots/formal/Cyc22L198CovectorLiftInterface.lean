module

public import Cyc22L198WindowInterface

public section

namespace RF.CyclicRootRoles.At22.Overlap
open scoped BigOperators Classical
noncomputable section
variable {T : Type} [CommRing T]
variable {I : Ideal Ambient} {f : Ambient →+* T}

/-- Homomorphism induced on the quotient by an ideal killed by the given map. -/
@[expose] def factorAt (hf : I ≤ RingHom.ker f) : (Ambient ⧸ I) →+* T :=
  Ideal.Quotient.lift I f (fun _ hv => hf hv)

theorem factor_mk (hf : I ≤ RingHom.ker f) (u : Ambient) :
    factorAt hf (Ideal.Quotient.mk I u) = f u := by
  rfl

/-- Map from the original ring into the localization of its quotient. -/
abbrev incMap (hf : I ≤ RingHom.ker f) : Ambient →+* Window (factorAt hf) :=
  (read (factorAt hf)).comp (Ideal.Quotient.mk I)

theorem back_into (hf : I ≤ RingHom.ker f) :
    (back (factorAt hf)).comp (incMap hf) = f := by
  apply DFunLike.ext
  intro u
  change back (factorAt hf) (read (factorAt hf) (Ideal.Quotient.mk I u)) = f u
  rw [read_back, factor_mk]

theorem included (hf : I ≤ RingHom.ker f) : I ≤ RingHom.ker (incMap hf) := by
  intro u hu
  change read (factorAt hf) (Ideal.Quotient.mk I u) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hu, map_zero]

theorem unit_into (hf : I ≤ RingHom.ker f) {u : Ambient}
    (hu : IsUnit (f u)) : IsUnit (incMap hf u) := by
  apply allowed (factorAt hf) (Ideal.Quotient.mk I u)
  rwa [factor_mk]

theorem clear_into (hf : I ≤ RingHom.ker f) {u : Ambient} (hu : incMap hf u = 0) :
    ∃ v : Ambient, IsUnit (f v) ∧ v*u ∈ I := by
  obtain ⟨y,hy⟩ := (read_zero (factorAt hf) (Ideal.Quotient.mk I u)).mp hu
  obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective (I := I) y.val
  refine ⟨v, ?_, ?_⟩
  · rw [← factor_mk hf v, hv]
    exact y.property
  rw [← hv, ← map_mul] at hy
  exact Ideal.Quotient.eq_zero_iff_mem.mp hy

end
end RF.CyclicRootRoles.At22.Overlap
