module

public import BHMainPlantKernel
public import Mathlib.Data.Matrix.Mul

public section

noncomputable section
namespace BHMain.Plant.Fourier
open scoped ComplexConjugate
open Butson.TensorScale.Literal.Bridge (letters)

variable {m : ℕ} {D : Type} [Fintype D] [DecidableEq D] [NeZero m] {ζ : ℂ}

private theorem select_mode (hz : IsPrimitiveRoot ζ m) (a b : Axis m D) (c : ℂ) :
    (∑ y : Axis m D,
      (Fintype.card (Axis m D) : ℂ)⁻¹ * (c * conj (char ζ a y)) *
        ((Fintype.card (Axis m D) : ℂ)⁻¹ * char ζ b y)) =
      if a=b then (Fintype.card (Axis m D) : ℂ)⁻¹*c else 0 := by
  let n := (Fintype.card (Axis m D) : ℂ)
  calc
    _ = n⁻¹*(n⁻¹*c) * (∑ y : Axis m D, conj (char ζ a y) * char ζ b y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro y _
      dsimp [n]
      ring
    _ = _ := by
      rw [orthogonal hz]
      by_cases eq : a=b
      · simp only [ite_eq_left eq]
        change n⁻¹*(n⁻¹*c)*n=n⁻¹*c
        have hn : n≠0 := volume_ne m D
        calc
          _ = (n⁻¹*n)*(n⁻¹*c) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hn, one_mul]
      · simp [eq]

/-- One input support block B, one output support block A. -/
theorem send_chord (hz : IsPrimitiveRoot ζ m) (P : Family m D) (u : (ZMod m)ˣ)
    (A B : Block m D) :
    (letters m (H P ζ) u).mulVec (beam ζ (chord P (u : ZMod m) B A)) =
      beam ζ (chord P (-(u : ZMod m)) A B) := by
  funext i
  rcases i with ⟨⟨z,s⟩,k,x⟩
  let C : Block m D := (s,k)
  let y : Axis m D := (z,x)
  change (∑ l : Cell m D, letters m (H P ζ) u (place C y) l *
      beam ζ (chord P (u : ZMod m) B A) l) =
    beam ζ (chord P (-(u : ZMod m)) A B) (place C y)
  rw [collapse, beam_place]
  change (∑ t : Axis m D, letters m (H P ζ) u (place C y) (place B t) *
      ((Fintype.card (Axis m D) : ℂ)⁻¹ * char ζ (offset P (u : ZMod m) B A) t)) =
    if C=A then (Fintype.card (Axis m D) : ℂ)⁻¹ *
      char ζ (offset P (-(u : ZMod m)) A B) y else 0
  simp only [block_kernel hz P u]
  rw [select_mode hz]
  by_cases eq : C=A
  · rw [eq]; simp
  · have diff : offset P (u : ZMod m) B C ≠ offset P (u : ZMod m) B A :=
      fun e => eq (offset_injective P (inverse_residue u) B e)
    rw [ite_eq_right diff, ite_eq_right eq]

/-- Pullback by F_u: applying B_u to the column at F_u(p) returns p. -/
theorem beam_step (hz : IsPrimitiveRoot ζ m) (P : Family m D) (u : (ZMod m)ˣ)
    (p : Site m D) :
    (letters m (H P ζ) u).mulVec (beam ζ (unitLetter P u p)) = beam ζ p := by
  let w := (u : ZMod m)
  let v := ((u⁻¹ : (ZMod m)ˣ) : ZMod m)
  have wv : w*v=1 := inverse_residue u
  have e := send_chord hz P u (block p) (block (step P w v p))
  rw [chord_step P wv p, chord_return P wv p] at e
  exact e

theorem beam_image (hz : IsPrimitiveRoot ζ m) (P : Family m D) (u : (ZMod m)ˣ)
    (p : Site m D) :
    (letters m (H P ζ) u).mulVec (beam ζ p) = beam ζ ((unitLetter P u).symm p) := by
  have e := beam_step hz P u ((unitLetter P u).symm p)
  rw [Equiv.apply_symm_apply] at e
  exact e

end BHMain.Plant.Fourier
end
