module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank

public section

/-! Three finite matrix identities. R extracts coordinates; L witnesses
that nothing outside the displayed columns survives the equations. -/

noncomputable section
namespace Butson.EightGap.Spin

/-- Candidate kernel basis, coordinate reader and complementary row witness. -/
structure Frame (K J E : Type) (d : ℕ) where
  /-- Columns proposed as a basis of the kernel. -/
  N : Matrix E (Fin d) K
  /-- Map from ambient entries to the proposed free coordinates. -/
  R : Matrix (Fin d) E K
  /-- Multiplier of the constraints giving the complementary projection. -/
  L : Matrix E J K

namespace Frame

variable {K J E : Type} [Field K] [Fintype E] [Fintype J] [DecidableEq E] {d : ℕ}

/-- The proposed columns solve the system, have a left inverse and span the kernel. -/
@[expose] def Checks (f : Frame K J E d) (A : Matrix J E K) : Prop :=
  A * f.N = 0 ∧ f.R * f.N = 1 ∧ f.N * f.R + f.L * A = 1

/-- Apply the coefficient embedding to all three matrices of the kernel description. -/
def embed (f : Frame K J E d) (σ : K →+* ℂ) : Frame ℂ J E d :=
  ⟨f.N.map σ, f.R.map σ, f.L.map σ⟩

theorem castChecks {f : Frame K J E d} {A : Matrix J E K}
    (c : f.Checks A) (σ : K →+* ℂ) : (f.embed σ).Checks (A.map σ) := by
  change A.map σ * f.N.map σ = 0 ∧ f.R.map σ * f.N.map σ = 1 ∧
    f.N.map σ * f.R.map σ + f.L.map σ * A.map σ = 1
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, c.1]
    apply Matrix.ext
    intro i j
    exact map_zero σ
  · rw [← Matrix.map_mul, c.2.1]
    exact Matrix.map_one σ (map_zero σ) (map_one σ)
  · rw [← Matrix.map_mul, ← Matrix.map_mul]
    calc
      _ = (f.N * f.R + f.L * A).map σ := by
        apply Matrix.ext
        intro i j
        exact (map_add σ ((f.N * f.R) i j) ((f.L * A) i j)).symm
      _ = _ := by rw [c.2.2]; exact Matrix.map_one σ (map_zero σ) (map_one σ)

/-- Recover a kernel vector from its free coordinates and conversely. -/
def coordinates {f : Frame ℂ J E d} {A : Matrix J E ℂ} (c : f.Checks A)
    (T : Submodule ℂ (E → ℂ)) (link : ∀ x, x ∈ T ↔ A.mulVec x = 0) :
    T ≃ₗ[ℂ] (Fin d → ℂ) where
  toFun x := f.R.mulVec x.val
  invFun y := ⟨f.N.mulVec y, (link _).mpr (by
    rw [Matrix.mulVec_mulVec, c.1, Matrix.zero_mulVec])⟩
  left_inv x := by
    apply Subtype.ext
    change f.N.mulVec (f.R.mulVec x.val) = x.val
    have hx := (link _).mp x.property
    have h := congrArg (fun M : Matrix E E ℂ => M.mulVec x.val) c.2.2
    change (f.N * f.R + f.L * A).mulVec x.val = (1 : Matrix E E ℂ).mulVec x.val at h
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hx, Matrix.mulVec_zero, add_zero, Matrix.one_mulVec] at h
    exact h
  right_inv y := by
    change f.R.mulVec (f.N.mulVec y) = y
    rw [Matrix.mulVec_mulVec, c.2.1, Matrix.one_mulVec]
  map_add' x y := Matrix.mulVec_add f.R x.val y.val
  map_smul' a x := Matrix.mulVec_smul f.R a x.val

theorem read {f : Frame K J E d} {A : Matrix J E K} (c : f.Checks A)
    (σ : K →+* ℂ) (T : Submodule ℂ (E → ℂ))
    (link : ∀ x, x ∈ T ↔ (A.map σ).mulVec x = 0) :
    Module.finrank ℂ T = d := by
  rw [LinearEquiv.finrank_eq (coordinates (castChecks c σ) T link)]
  simp

end Frame
end Butson.EightGap.Spin
end
