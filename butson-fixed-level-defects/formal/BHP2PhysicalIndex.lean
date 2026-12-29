module

public import BHP2BeamIndex
public import BHP2GeneratedLetters
public import BHMainPlantRecovery
public import BHT1LiteralGroup
public import Mathlib.Data.Matrix.Mul

public section

noncomputable section
namespace BHP2Finite.PhysicalGroup
open BHMain.Plant BHMain.Plant.Fourier
open Butson.TensorScale
open Butson.SheetMeasure.Physical (Balanced)

variable {m : ℕ} [NeZero m] {D : Type} [Fintype D] [DecidableEq D] {ζ : ℂ}

/-- Action of the unitary group on the labeled Fourier vectors by matrix multiplication. -/
def matrixFrame (hz : IsPrimitiveRoot ζ m) :
    Frame (Literal.Ambient (Axis m D)) (Site m D) (Cell m D → ℂ) where
  act g x := (Literal.forget (Axis m D) g).mulVec x
  mul := by
    intro g h x
    rw [map_mul, Matrix.mulVec_mulVec]
  unit := by
    intro x
    rw [map_one, Matrix.one_mulVec]
  beam := BHMain.Plant.Fourier.beam ζ
  injective := beam_injective hz
  detect := by
    intro g h test
    apply Subtype.ext
    exact beam_ext hz test

/-- One common beam basis, all unit labels and the exact unit-one subgroup. -/
theorem identify (hz : IsPrimitiveRoot ζ m) (P : Family m D)
    (ht : ∀ i j, H P ζ i j ^ m = 1) (hb : Balanced (H P ζ)) :
    let J := Literal.joint (H P ζ) hz ht hb
    let C := Literal.cyclic (H P ζ) hz ht hb
    ∃ e : J ≃* Generated.joint P,
      (∀ (g : J) (p : Site m D),
        (Literal.forget (Axis m D) g.val).mulVec (beam ζ p) = beam ζ ((e g).val p)) ∧
      (∀ w, e (Literal.liftLetter (H P ζ) hz ht hb w) = (Generated.atUnit P w)⁻¹) ∧
      Finite ↥J ∧ Finite ↥C ∧
      C.map (e : J →* Generated.joint P) = Generated.cyclic P ∧
      C.index = (Generated.cyclic P).index := by
  intro J C
  let F := matrixFrame (D := D) hz
  have one (w : (ZMod m)ˣ) :
      F.tracks (Literal.letter (H P ζ) hz ht hb w) (unitLetter P w)⁻¹ :=
    fun p => beam_image hz P w p
  have descent : ∃ e : J ≃* Generated.joint P,
      ∀ g : J, F.tracks g.val (e g).val :=
    F.transfer (Literal.letter (H P ζ) hz ht hb) (unitLetter P) one
  obtain ⟨e, tracks⟩ := descent
  have image (w : (ZMod m)ˣ) :
      e (Literal.liftLetter (H P ζ) hz ht hb w) = (Generated.atUnit P w)⁻¹ := by
    apply Subtype.ext
    refine F.uniq_perm (tracks (Literal.liftLetter (H P ζ) hz ht hb w)) ?_
    rw [Literal.liftLetter_for_readback]
    exact one w
  refine ⟨e, fun g p => tracks g p, image, ?_⟩
  have hc :
      C = (Subgroup.closure ({Literal.liftLetter (H P ζ) hz ht hb 1} : Set J)).topologicalClosure :=
    Literal.cyclic_for_readback (H P ζ) hz ht hb
  rw [hc]
  exact Frame.carry e (Literal.liftLetter (H P ζ) hz ht hb 1) (Generated.atUnit P 1) (image 1)

theorem large (hz : IsPrimitiveRoot ζ m) (P : Family m D)
    (ht : ∀ i j, H P ζ i j ^ m = 1) (hb : Balanced (H P ζ))
    {e : Vec m D} {T : ℕ → Vec m D} {u v : ZMod m} {B : ℕ}
    (h : Plan P e T v (m*B)) (uv : u*v = 1) :
    Finite ↥(Literal.joint (H P ζ) hz ht hb) ∧
    Finite ↥(Literal.cyclic (H P ζ) hz ht hb) ∧
    B < (Literal.cyclic (H P ζ) hz ht hb).index := by
  obtain ⟨_, _, _, hj, hc, _, eq⟩ := identify hz P ht hb
  exact ⟨hj, hc, by rw [eq]; exact Generated.large P h uv⟩

end BHP2Finite.PhysicalGroup
