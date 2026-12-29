module

public import BHP3FrameTravel

public section

/- Local coordinates are the first line and three following columns
of the very same encode for every exponent. -/
namespace BHP3Rect.Paired
open Gauss Spectrum

/-- Expand one four-coordinate vector at the representative frequency of its type. -/
@[expose] noncomputable def localSeed (χ : Phase ℂ) (s : Bool) (f : Cell → ℂ) : Tape ℂ :=
  expand χ (base s) ((encode s).mulVec f)

/-- Apply the scalar and three-dimensional parts of the local Fourier action. -/
@[expose] noncomputable def switchCell (s : Bool) (b t : ℂ) (f : Cell → ℂ) : Cell → ℂ
  | .inl a => spare s t * f (.inl a)
  | .inr i => (((5*b) • triple s t).mulVec (fun j => f (.inr j))) i

variable {χ : Phase ℂ} {b : ℂ} {u v : F}

theorem seed_injective (χ : Phase ℂ) (s : Bool) (hb : 10*b = 1) :
    Function.Injective (localSeed χ s) := by
  intro f g he
  have hm : (encode s).mulVec f = (encode s).mulVec g := by
    funext i
    exact (origin χ (base s) _ i).symm.trans
      ((congrFun he (site i 0)).trans (origin χ (base s) _ i))
  have h := congrArg (fun z => (extract s (5*b)).mulVec z) hm
  simpa only [Matrix.mulVec_mulVec, extract_encode (half hb), Matrix.one_mulVec] using h

theorem seed_fiber (hn : χ.val 1 ≠ 1) (s : Bool) (f : Cell → ℂ)
    (h0 : s = false → f (.inl ()) = 0) : Fiber χ (base s) (localSeed χ s f) := by
  refine ⟨active_expand χ _ _,?_⟩
  cases s
  · have he : (encode false).mulVec f = genericIn (fun i => f (.inr i)) := by
      rw [encode_action]
      funext i
      rcases i with ⟨p,q⟩
      cases p <;> cases q <;> simp [mix, genericIn, h0 rfl]
    rw [localSeed, he]
    exact generic_W hn (fun i => f (.inr i))
  · exact special_W hn (active_expand χ (3,1) ((encode true).mulVec f))

theorem seed_block (hn : χ.val 1 ≠ 1) (hb : 10*b = 1)
    (hu : u*v = 1) (s : Bool) :
    block χ b u (base s) = (5*b) • four s χ v := by
  apply Matrix.ext
  intro i j
  have he : (2*b) * gaussian χ u (base s) i j = four s χ v i j := by
    cases s
    · exact first_entry χ hn b hb hu i j
    · exact second_entry χ hn b hb hu i j
  change b * gaussian χ u (base s) i j = (5*b) * four s χ v i j
  rw [← he, ← mul_assoc, show (5*b)*(2*b) = b by linear_combination b * hb]

theorem seed_action (hn : χ.val 1 ≠ 1) (hb : 10*b = 1) (hu : u*v = 1)
    (s : Bool) (f : Cell → ℂ) :
    (literal χ b u).mulVec (localSeed χ s f) = localSeed χ s (switchCell s b (χ.val v) f) := by
  rw [localSeed, localSeed, intertwine, seed_block hn hb hu, Matrix.mulVec_mulVec,
    separate, ← Matrix.mulVec_mulVec, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  apply congrArg (expand χ (base s))
  apply congrArg (encode s).mulVec
  funext i
  rcases i with (a|j)
  · simp [switchCell, half hb]
  · rfl

end BHP3Rect.Paired
