module

public import Order25LinesEntries
public import Order25RowFactor
import Order25OverlapExponent
import Order25OverlapGains
import Order25LinesRecognition

/-! Relate simultaneous row and column translations to the original complex matrix. -/

public section

namespace Order25.RowIncidence.Physical
open LegendrePairs.Order25.Lines (Square Chart RowArm Decodes A row_arm_iff)

theorem overlap {H : Square} {B : Chart} (h : Decodes H B) :
    RowArm (fun i j => H j i) ↔ Common B.π := by
  obtain ⟨R,S,a,b,e⟩ := h
  have t := ordered (H := H) (X := fun i j => A B i j + a i + b j) R S e
  exact t.trans ((shear (A B) a b).trans (directions B))

theorem original {H : Square} {B : Chart} (h : Decodes H B) :
    RowArm H ∧ (RowArm (fun i j => H j i) ↔
      ∀ k, Geometry.normal (B.π k) = Geometry.normal (B.π 0)) :=
  ⟨((row_arm_iff H).mpr ⟨B,h⟩).2,(overlap h).trans (constant _)⟩

end Order25.RowIncidence.Physical
