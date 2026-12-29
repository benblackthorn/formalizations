module

public import Order25PrintedCrossedPhysicalStatement
public import Order25CrossedPhysicalBridge
public import Order25FifthProfileChart

/-! Verify the crossed action and its fixed points in the original matrix coordinates. -/

public section
noncomputable section
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
namespace Affine

open TransposeJoin
open LegendrePairs.Order25.FifthCensus
open ProfileData (PhysicalPhaseBoard Offsets)

namespace PhysicalCross

/-- Exchange argument order, with no sign, shift, reversal or phase change. -/
def offsetCoordinates : Offsets ≃ PhysicalPhaseBoard where
  toFun D i := ProfileData.raw D i.1 i.2
  invFun X s k := X (k,s)
  left_inv _ := rfl
  right_inv _ := rfl

theorem coordinate_read (D : Offsets) (X : PhysicalPhaseBoard) (s k : Five) :
    offsetCoordinates D (k,s) = D s k ∧ offsetCoordinates.symm X s k = X (k,s) :=
  ⟨rfl,rfl⟩

theorem original_pullback (p y r z : Five) (D : Offsets) :
    label (offsetCoordinates (fun s k => D (r*k+z) (p*s+y))) =
      chartLinear (crossed p y r z (chartLinear.symm (label (offsetCoordinates D)))) :=
  ordered_pullback p y r z (offsetCoordinates D)

/-- This is the exact plain-profile relation of the physical page theorem.
It is oriented from D to E, so subtract D from E, not the reverse. -/
theorem label_strip (D E : Offsets) :
    label (offsetCoordinates D) = label (offsetCoordinates E) ↔
      ProfileData.strip ProfileData.plain D E := by
  rw [eq_comm,label_eq]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v.1,v.2.1,v.2.2.1,v.2.2.2,?_⟩
    intro s k
    have h := hv s k
    change E s k - D s k = v.1 s + v.2.1 k + v.2.2.1 s*k + v.2.2.2 k*s at h
    change E s k = D s k + (v.1 s + v.2.1 k + k*v.2.2.1 s + s*v.2.2.2 k)
    calc
      _ = D s k + (E s k - D s k) := by ring
      _ = _ := by rw [h]; ring
  · rintro ⟨f,g,j,h,e⟩
    refine ⟨(f,g,j,h),?_⟩
    intro s k
    change ∀ s k, E s k = D s k + (f s + g k + k*j s + s*h k) at e
    change E s k - D s k = f s + g k + j s*k + h k*s
    rw [e s k]
    ring

end PhysicalCross
open PhysicalCross

/-- The labelled grid dimensions, the actual quotient map, and the physical fixed spaces. -/
theorem crossed_physical_native :
    printedCrossedAffineClaim ∧
    (∀ D E : Offsets, label (offsetCoordinates D) = label (offsetCoordinates E) ↔
      ProfileData.strip ProfileData.plain D E) ∧
    ∃ T : Grid ≃ₗ[Five] PlainPage,
      (∀ b : Grid, T b = label (fun i => face b i.2 i.1)) ∧
      (∀ c : Aff, ∀ X : PhysicalPhaseBoard,
        label (fun i => X (i.2,c.1.val*i.1+c.2)) =
          T (J c.1.val c.2 (T.symm (label X)))) ∧
      ∀ c : Aff, ∃ U : Submodule Five PlainPage,
        (∀ X : PhysicalPhaseBoard,
          label X ∈ U ↔ label X = label (fun i => X (i.2,c.1.val*i.1+c.2))) ∧
        Module.finrank Five U = (![6,2,3,1,1] : Fin 5 → ℕ) (crossedType c) :=
  ⟨physical_affine_native.1,label_strip,physical_affine_native.2⟩

/-- Use the displayed nine monomials on the actual quotient, not a surrogate action. -/
theorem printedCrossedPhysical : printedCrossedPhysicalClaim :=
  crossed_physical_native

end Affine
end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
end
