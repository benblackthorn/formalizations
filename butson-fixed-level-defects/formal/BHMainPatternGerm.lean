module

public import BHMainPatternExtract

public section

noncomputable section

namespace BHMain.Pattern
open BHT11Amplify (hadamard full rational)
open scoped BigOperators ComplexConjugate

variable {I : Type} [Fintype I] {H : Matrix I I ℂ} {X : Matrix I I ℝ}

/-- Rotate each entry of `H` at the constant angular speed specified by `X`. -/
@[expose] def path (H : Matrix I I ℂ) (X : Matrix I I ℝ) (t : ℝ) : Matrix I I ℂ :=
  Matrix.of fun i j => perturbed (H i j) (X i j) t

/-- The straight phase path stays Hadamard on a neighborhood of zero. -/
@[expose] def Germ (H : Matrix I I ℂ) (X : Matrix I I ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → hadamard (path H X t)

theorem germ_interval (h : Germ H X) : Straight H X := by
  obtain ⟨δ,pos,cert⟩ := h
  exact ⟨-δ,δ,by linarith,fun t lo hi => (cert t (abs_lt.mpr ⟨lo,hi⟩)).2.2⟩

theorem interval_path (hh : hadamard H) (h : Straight H X) (t : ℝ) :
    hadamard (path H X t) := by
  have cancel := straight_cancels (extract_row I) h
  have flat (i j : I) :
      path H X t i j * conj (path H X t i j) = 1 := by
    rw [path, Matrix.of_apply, ordered_phase, hh.1, sub_self]
    simp [tone]
  refine ⟨flat, ?_, ?_⟩
  · intro i
    simp_rw [flat]
    simp
  · intro i k ne
    simp only [path, Matrix.of_apply, ordered_phase]
    refine grouped (fun j => X i j - X k j) (fun j => H i j * conj (H k j))
      (fun j => tone (X i j - X k j) t) (cancel i k ne) ?_
    intro j l eq
    exact congrArg (fun a => tone a t) eq

theorem germ_iff (hh : hadamard H) : Germ H X ↔ Straight H X :=
  ⟨germ_interval, fun h => ⟨1,one_pos,fun t _ => interval_path hh h t⟩⟩

/-- Real dimension spanned by velocities of straight phase curves. -/
@[expose] def velocities (H : Matrix I I ℂ) : ℕ :=
  Module.finrank ℝ ↥(Submodule.span ℝ {X : Matrix I I ℝ | Germ H X})

theorem germ_bound (hh : hadamard H) : velocities H ≤ rational H := by
  have e : {Y : Matrix I I ℝ | Germ H Y} = {Y : Matrix I I ℝ | Straight H Y} := by
    apply Set.ext
    intro Y
    exact germ_iff hh
  unfold velocities
  rw [e]
  exact velocity_bound H

theorem relative (hh : hadamard H) :
    (velocities H : ℝ) / full Complex.ofRealHom H ≤
    (rational H : ℝ) / full Complex.ofRealHom H :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (germ_bound hh)) (Nat.cast_nonneg _)

end BHMain.Pattern
