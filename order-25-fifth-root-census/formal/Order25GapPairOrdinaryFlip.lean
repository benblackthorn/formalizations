module

public import Order25GapPairOrdinaryFrame
import Order25GapPairLapRank
import Order25LinesEntries

public section

/- The same physical four-entry operator commutes with simultaneous
   exchange of the axes. This is a statement over each original field. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone_unit)
open scoped ComplexConjugate

variable {A : EMatrix} {K : Type} [Field K]

/-- Transpose a velocity matrix without changing its scalars. -/
def exchange (X : Matrix Axis Axis K) : Matrix Axis Axis K :=
  Matrix.of fun i j => X j i

theorem flip_fixed (h : Complete A) (σ : K →+* ℂ) (X : Matrix Axis Axis K) :
    X ∈ tangent σ (entries phase A) ↔
      actOn (entries phase A) (extend σ X) = extend σ X := by
  let H := entries phase A
  have flat (i j : Axis) : H i j * conj (H i j) = 1 := tone_unit (A i j)
  change X ∈ eqs σ H ↔ actOn H (extend σ X) = extend σ X
  rw [eqs_iff_rows]
  constructor
  · intro e
    apply Matrix.ext
    intro i j
    exact congrFun ((act_row H (extend σ X) i).trans
      ((congrArg (restore H i) (e i).symm).trans (restore_coeff H h.2 flat i _))) j
  · intro e i
    have z := congrArg (fun T : V => T i) e
    change actOn H (extend σ X) i = extend σ X i at z
    rw [act_row] at z
    exact (congrArg (coeff H i) z.symm).trans (coeff_restore H h.1 flat i _)

theorem exchange_act (H : Square) (X : V) :
    actOn (turn H) (exchange X) = exchange (actOn H X) := by
  apply Matrix.ext
  intro i j
  change (∑ l, ∑ m, rectangle (turn H) i j l m * X m l) =
    ∑ m, ∑ l, rectangle H j i m l * X m l
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [rectangle,turn]
  rw [mul_comm (H m i) (H j l)]

theorem flip_mem (h : Complete A) (σ : K →+* ℂ) {X : Matrix Axis Axis K}
    (e : X ∈ tangent σ (entries phase A)) :
    exchange X ∈ tangent σ (entries phase (transposed A)) := by
  rw [flip_fixed (gram_flip h)]
  change actOn (turn (entries phase A)) (exchange (extend σ X)) = exchange (extend σ X)
  rw [exchange_act,(flip_fixed h σ X).mp e]

/-- Transposition identifies the tangent spaces when both Gram identities hold. -/
def flipFrame (h : Complete A) (σ : K →+* ℂ) :
    ↥(tangent σ (entries phase A)) ≃ₗ[K] ↥(tangent σ (entries phase (transposed A))) where
  toFun x := ⟨exchange x.val,flip_mem h σ x.property⟩
  invFun y := ⟨exchange y.val,flip_mem (gram_flip h) σ y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flip_defect (h : Complete A) (K : Type) [Field K] [Algebra K ℂ] :
    defect K phase A = defect K phase (transposed A) := by
  have v := (flipFrame h (algebraMap K ℂ)).finrank_eq
  rw [← full_read (algebraMap K ℂ) (entries phase A),
    ← full_read (algebraMap K ℂ) (entries phase (transposed A)),Strips.cost_at_origin K A h.1,
    Strips.cost_at_origin K (transposed A) h.2] at v
  exact Nat.add_right_cancel v

theorem flip_signed (h : Complete A) : signed phase A = signed phase (transposed A) := by
  rw [signed,signed,flip_defect h ℝ,flip_defect h ℚ]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected
end
