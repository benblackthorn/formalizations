module

public import Order25GapPairResidual
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/- Sampling on the original physical coordinates. No chosen right rank
   or externally supplied matrix of pivots. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Sampling

/-- A matrix of velocities over K with the original 25 row and column labels. -/
abbrev Mat (K : Type) := Matrix Axis Axis K
/-- A pair of sites selects one entry of a velocity matrix. -/
abbrev Cell := Axis × Axis

variable {K : Type} [Field K]

/-- Read the entry of X at the specified row and column. -/
@[expose]
def read (X : Mat K) (p : Cell) : K := X p.1 p.2

/-- On the selected cells the matrix is one at p and zero at every other cell. -/
@[expose]
def hit (J : Finset Cell) (p : Cell) (X : Mat K) : Prop :=
  ∀ q ∈ J, read X q = if q=p then 1 else 0

/-- For each selected cell some matrix in S isolates that cell on the sample set. -/
@[expose]
def probes (S : Submodule K (Mat K)) (J : Finset Cell) : Prop :=
  ∀ p ∈ J, ∃ X ∈ S, hit J p X

/-- Restriction to the sample cells determines each matrix and realizes every coordinate vector. -/
structure Exact (S : Submodule K (Mat K)) (J : Finset Cell) : Prop where
  zero : ∀ X ∈ S, (∀ p ∈ J, read X p = 0) → X = 0
  fill : probes S J

variable {S : Submodule K (Mat K)} {J : Finset Cell}

/-- The linear functional on S that reads the entry at p. -/
def coord (S : Submodule K (Mat K)) (p : Cell) : ↥S →ₗ[K] K where
  toFun X := read X.val p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem probe_subtype (h : Exact S J) (p : ↥J) :
    ∃ X : ↥S, hit J p.val X.val := by
  obtain ⟨X,hX,ok⟩ := h.fill p.val p.property
  exact ⟨⟨X,hX⟩,ok⟩

/-- A matrix in S whose samples form the coordinate vector at p. -/
def column (h : Exact S J) (p : ↥J) : ↥S := Classical.choose (probe_subtype h p)

/-- Reconstruct a matrix as the sum of the sample values times their coordinate matrices. -/
def interpolate (h : Exact S J) (x : ↥J → K) : ↥S :=
  ∑ p : ↥J, x p • column h p

theorem sample_back (h : Exact S J) (x : ↥J → K) (q : ↥J) :
    read (interpolate h x).val q.val = x q := by
  change coord S q.val (∑ p : ↥J, x p • column h p) = x q
  have delta (p : ↥J) : coord S q.val (column h p) = if q.val=p.val then 1 else 0 :=
    Classical.choose_spec (probe_subtype h p) q.val q.property
  rw [map_sum,Finset.sum_eq_single q]
  · rw [map_smul,delta,ite_eq_left rfl,smul_eq_mul,mul_one]
  · intro p _ ne
    have hn : q.val ≠ p.val := fun e => ne (Subtype.ext e.symm)
    rw [map_smul,delta,ite_eq_right hn,smul_zero]
  · simp

/-- Restriction to the selected cells gives linear coordinates on S. -/
def samples (h : Exact S J) : ↥S ≃ₗ[K] (↥J → K) where
  toFun X p := read X.val p.val
  invFun := interpolate h
  left_inv X := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h.zero
    · exact S.sub_mem (interpolate h (fun p => read X.val p.val)).property X.property
    · intro p hp
      let x := fun q : ↥J => read X.val q.val
      change read (interpolate h x).val p - read X.val p = 0
      exact sub_eq_zero.mpr (sample_back h x ⟨p,hp⟩)
  right_inv x := funext (sample_back h x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dimension (h : Exact S J) : Module.finrank K ↥S = Fintype.card ↥J := by
  rw [(samples h).finrank_eq,Module.finrank_pi]

theorem transfer {σ : K →+* ℂ} {p : Cell} {X : Mat K} (h : hit J p X) :
    hit J p (extend σ X) := by
  intro q hq
  change σ (read X q) = _
  rw [h q hq]
  by_cases e : q=p <;> simp [e]

end LegendrePairs.Order25.FifthCensus.GapPair.Sampling
end
