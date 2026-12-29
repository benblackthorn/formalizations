module

public import Order25GapPairStripCommon
import Order25LinesEntries
import Order25GapPairTriangles
import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/- The same algebraMap, two actual marked axes and all 625 columns.
   This comparison works before choosing a normal form. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (Gram tone tone_sub axis_card)
open scoped ComplexConjugate

section
variable (K : Type) [Field K] [Algebra K ℂ]

/-- Velocity functions satisfying the first-order equations with row and column c held fixed. -/
def tap (A : EMatrix) (c : Axis) : Submodule K (Motion K) where
  carrier := {X | Matrix.of X ∈ marked (algebraMap K ℂ) (entries phase A) c c}
  zero_mem' := (marked (algebraMap K ℂ) (entries phase A) c c).zero_mem
  add_mem' := by
    intro X Y hx hy
    exact (marked (algebraMap K ℂ) (entries phase A) c c).add_mem hx hy
  smul_mem' := by
    intro t X hx
    exact (marked (algebraMap K ℂ) (entries phase A) c c).smul_mem t hx

/-- The linear identification of dephased velocity functions with the corresponding matrices. -/
def tapped (A : EMatrix) (c : Axis) :
    ↥(tap K A c) ≃ₗ[K] ↥(marked (algebraMap K ℂ) (entries phase A) c c) where
  toFun X := ⟨Matrix.of X.val,X.property⟩
  invFun Y := ⟨fun i j => Y.val i j,Y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tap_iff (A : EMatrix) (c : Axis) :
    velocities K phase A c = (tap K A c : Set (Motion K)) := by
  apply Set.ext
  intro X
  have eqn (i r : Axis) : residual phase A X i r =
      rowValue (algebraMap K ℂ) (entries phase A) (Matrix.of X) i r := by
    unfold residual rowValue
    refine Finset.sum_congr rfl fun j _ => ?_
    change tone (A i j - A r j) * algebraMap K ℂ (X i j-X r j) =
      tone (A i j) * conj (tone (A r j)) * (algebraMap K ℂ (X i j) - algebraMap K ℂ (X r j))
    rw [tone_sub,map_sub]
  constructor
  · rintro ⟨h,hr,hc⟩
    exact ⟨fun i r n => (eqn i r).symm.trans (h i r n),hc,hr⟩
  · rintro ⟨h,hc,hr⟩
    exact ⟨fun i r n => (eqn i r).trans (h i r n),hr,hc⟩

theorem velocity_iff (A : EMatrix) (c : Axis) (X : Motion K) :
    X ∈ velocities K phase A c ↔
      Matrix.of X ∈ marked (algebraMap K ℂ) (entries phase A) c c := by
  rw [tap_iff]; rfl

theorem read_defect (A : EMatrix) :
    defect K phase A = markDim (algebraMap K ℂ) (entries phase A) origin origin := by
  rw [defect,tap_iff,Submodule.span_eq,mark_read]
  exact (tapped K A origin).finrank_eq

theorem cost_of_marks (A : EMatrix) (h : Gram (entries phase A)) (i j : Axis) :
    fullDim (algebraMap K ℂ) (entries phase A) =
    markDim (algebraMap K ℂ) (entries phase A) i j + 49 := by
  have e := (splitBorders (algebraMap K ℂ) h i j).finrank_eq
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_prod,
    CommSemiring.finrank_self,Module.finrank_pi,axis_card] at e
  rw [full_read,mark_read]
  have trim (s t : ℕ) (ok : s + 1 = t + (25 + 25)) : s = t + 49 :=
    Nat.add_right_cancel (show s + 1 = t + 49 + 1 from ok)
  exact trim _ _ e

theorem cost_at_origin (A : EMatrix) (h : Gram (entries phase A)) :
    fullDim (algebraMap K ℂ) (entries phase A) = defect K phase A + 49 := by
  rw [read_defect,cost_of_marks K A h origin origin]

end

/-- The complex primary solutions of the exceptional profile in Fourier coordinates. -/
abbrev Active (d : Sheet) := packet (tangent (RingHom.id ℂ) (raw d 1))

theorem active_iff (d : Sheet) (x : Modes) : x ∈ Active d ↔ Visible d 1 x := by
  have h := eqs_visible d 1 one_ne_zero (fun i j => unpack x i j)
  change unpack x ∈ eqs (RingHom.id ℂ) (raw d 1) ↔ Visible d 1 (pack (unpack x)) at h
  rw [pack_unpack] at h
  exact h

theorem measured (d : Sheet) :
    defect ℝ phase (matrix d) + 49 = Module.finrank ℂ ↥(Active d) := by
  have gram : Gram (entries phase (matrix d)) := by
    rw [← raw_one]
    exact (grams d 1 one_ne_zero).1
  rw [← cost_at_origin ℝ _ gram,← raw_one]
  exact (real_dimension (raw d 1)).trans
    (representation (tangent (RingHom.id ℂ) (raw d 1))).finrank_eq.symm

theorem linear_bound {K A B : Type} [Field K] [AddCommGroup A] [AddCommGroup B]
    [Module K A] [Module K B] [Module.Finite K B]
    (f : A →ₗ[K] B) (h : Function.Injective f) :
    Module.finrank K A ≤ Module.finrank K B := by
  exact LinearMap.finrank_le_finrank_of_injective h

theorem all_pure (d : Sheet) (c : Axis) :
    velocities ℚ phase witness c ⊆ velocities ℚ phase (matrix d) c := by
  intro X h
  obtain ⟨hx,hr,hc⟩ := (witness_marks c X).mp h
  refine ⟨(original_test d X).mpr ?_,hr,hc⟩
  exact (irrelevant d 1 one_ne_zero (mixed_zero hx)).mpr
    ((every_edges true _).mp hx 1 one_ne_zero)

theorem rational_floor (d : Sheet) : 16 ≤ defect ℚ phase (matrix d) := by
  rw [← named_values.2.2.2.1]
  have incl := all_pure d (0,0)
  rw [tap_iff,tap_iff] at incl
  unfold defect
  rw [tap_iff,tap_iff,Submodule.span_eq,Submodule.span_eq]
  let f : ↥(tap ℚ witness (0,0)) →ₗ[ℚ] ↥(tap ℚ (matrix d) (0,0)) :=
    { toFun := fun x => ⟨x.val,incl x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply linear_bound f
  intro x y e
  have hxy := congrArg Subtype.val e
  exact Subtype.ext hxy

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
