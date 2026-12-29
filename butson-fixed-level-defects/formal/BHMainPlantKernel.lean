module

public import BHMainPlantBeams
public import BHT1LetterRanks

public section

noncomputable section
namespace BHMain.Plant.Fourier
open scoped ComplexConjugate
open Butson.TensorScale.Literal.Bridge (letters)

variable {m : ℕ} {D : Type}

/-- Frequency determined by the two block labels and the unit multiplier. -/
def offset (P : Family m D) (w : ZMod m) (A B : Block m D) : Axis m D :=
  (w*(A.2-B.2), scale w (diff (P A.2 A.1) (P A.2 B.1)))

/-- Coordinate over the first block with the frequency determined by the second. -/
@[expose] def chord (P : Family m D) (w : ZMod m) (A B : Block m D) : Site m D :=
  assemble A (offset P w A B)

theorem inverse_residue (u : (ZMod m)ˣ) :
    (u : ZMod m) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
  rcases u with ⟨w,v,wv,_⟩
  exact wv

private theorem cancel_offset {w v a b c : ZMod m} (wv : w*v=1)
    (eq : w*(a-b) = w*(a-c)) : b=c := by
  calc
    b = a-v*(w*(a-b)) := by rw [← mul_assoc, mul_comm v w, wv]; ring
    _ = a-v*(w*(a-c)) := by rw [eq]
    _ = c := by rw [← mul_assoc, mul_comm v w, wv]; ring

theorem offset_injective (P : Family m D) {w v : ZMod m} (wv : w*v=1) (A : Block m D) :
    Function.Injective (offset P w A) := by
  intro B C eq
  have e : w*(A.2-B.2) = w*(A.2-C.2) := congrArg Prod.fst eq
  refine Prod.ext ((P A.2).injective ?_) (cancel_offset wv e)
  funext i
  have t : w*(P A.2 A.1 i - P A.2 B.1 i) = w*(P A.2 A.1 i - P A.2 C.1 i) :=
    congrFun (congrArg Prod.snd eq) i
  exact cancel_offset wv t

theorem chord_step (P : Family m D) {w v : ZMod m} (wv : w*v=1) (p : Site m D) :
    chord P w (block (step P w v p)) (block p) = step P w v p := by
  rcases p with ⟨s,j,a,b⟩
  have head : w*((j+v*a)-j) = a := by
    calc
      _ = (w*v)*a := by ring
      _ = a := by rw [wv, one_mul]
  simp only [chord, block, step, assemble, offset, head]

theorem chord_return (P : Family m D) {w v : ZMod m} (wv : w*v=1) (p : Site m D) :
    chord P (-w) (block p) (block (step P w v p)) = p := by
  have neg : (-w)*(-v)=1 := by rw [neg_mul_neg, wv]
  have eq := chord_step P neg (step P w v p)
  rw [opposite P w v wv p] at eq
  exact eq

variable [Fintype D] [DecidableEq D] [NeZero m] {ζ : ℂ}

private theorem four (hz : IsPrimitiveRoot ζ m) (a b c d : ZMod m) :
    phase ζ a * conj (phase ζ b) * phase ζ c * conj (phase ζ d) =
      phase ζ ((a-b)+(c-d)) := by
  rw [phase_add hz, phase_sub hz, phase_sub hz]
  ring

/-- The ordered rectangle itself, not its transpose or a scalar multiple. -/
theorem block_kernel (hz : IsPrimitiveRoot ζ m) (P : Family m D) (u : (ZMod m)ˣ)
    (A B : Block m D) (x y : Axis m D) :
    letters m (H P ζ) u (place A x) (place B y) =
      (Fintype.card (Axis m D) : ℂ)⁻¹ *
        (char ζ (offset P (-(u : ZMod m)) A B) x *
          conj (char ζ (offset P (u : ZMod m) B A) y)) := by
  let i := place A x
  let k := place B y
  change (Fintype.card (Axis m D) : ℂ)⁻¹ *
    (H P ζ i.1 k.2 ^ (u : ZMod m).val * conj (H P ζ k.1 k.2 ^ (u : ZMod m).val) *
     H P ζ k.1 i.2 ^ (u : ZMod m).val * conj (H P ζ i.1 i.2 ^ (u : ZMod m).val)) = _
  simp only [powered hz]
  rw [four hz]
  unfold char
  rw [← phase_sub hz]
  refine congrArg (fun z : ZMod m => (Fintype.card (Axis m D) : ℂ)⁻¹ * phase ζ z) ?_
  simp only [i, k, place, digit, value, offset, dot_scale, dot_diff]
  ring

end BHMain.Plant.Fourier
end
