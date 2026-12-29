module

public import Order25LinesStatement
public import Mathlib.SetTheory.Cardinal.Finite
import Order25LinesMoves
import Mathlib.Tactic.Ring

/-! Count the normalized Fourier shifts by their values on a basis. -/

public section

namespace LegendrePairs.Order25.Lines

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- A shift by one vector of the original row plane, with the published column labels. -/
@[expose] def fourierShiftWord (g j : Axis) : F :=
  g.2*j.1 + j.2*g.1

private theorem fourierEntry (i j : Axis) : A Fourier i j = fourierShiftWord i j := by
  simp [A, Fourier, fourierShiftWord]

private theorem readFourierShiftWord (g : Axis) :
    (fourierShiftWord g (0,1), fourierShiftWord g (1,0)) = g := by
  apply Prod.ext <;> simp [fourierShiftWord]

theorem fourierShiftWord_moves (g : Axis) : Shift Fourier (fourierShiftWord g) := by
  refine ⟨?_, liftPerm (aff 1 g.1 one_ne_zero) (fun _ => aff 1 g.2 one_ne_zero),
    (fun _ => 0), ?_⟩
  · simp [fourierShiftWord]
  · intro i j
    change A Fourier (1*i.1+g.1,1*i.2+g.2) j =
      A Fourier i j + fourierShiftWord g j + 0
    simp only [fourierEntry, fourierShiftWord]
    ring

/-- Every normalized row multiplier on the Fourier chart is a unique row-plane shift. -/
theorem fourierShift_existsUnique (v : Axis → F) :
    Shift Fourier v ↔ ∃! g : Axis, v = fourierShiftWord g := by
  constructor
  · rintro ⟨vz, R, a, h⟩
    have az (i : Axis) : a i = 0 := by
      have t := h i (0,0)
      simpa [fourierEntry, fourierShiftWord, vz] using t.symm
    have e : v = fourierShiftWord (R (0,0)) := by
      funext j
      have t := h (0,0) j
      simpa [fourierEntry, fourierShiftWord, az] using t.symm
    refine ⟨R (0,0), e, ?_⟩
    intro g hg
    have eq := congrArg (fun w : Axis → F => (w (0,1), w (1,0))) (hg.symm.trans e)
    simpa only [readFourierShiftWord] using eq
  · rintro ⟨g, rfl, _⟩
    exact fourierShiftWord_moves g

/-- Two basis values parametrize all normalized projective translations of the Fourier matrix. -/
def fourierShiftEquiv : {v : Axis → F // Shift Fourier v} ≃ Axis where
  toFun v := (v.val (0,1), v.val (1,0))
  invFun g := ⟨fourierShiftWord g, fourierShiftWord_moves g⟩
  left_inv v := by
    apply Subtype.ext
    change fourierShiftWord (v.val (0,1), v.val (1,0)) = v.val
    obtain ⟨g, hg, _⟩ := (fourierShift_existsUnique v.val).mp v.property
    rw [hg, readFourierShiftWord]
  right_inv g := readFourierShiftWord g

theorem fourierNormalizedShiftCard : Nat.card {v : Axis → F // Shift Fourier v} = 25 := by
  have hF : Nat.card F = 5 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Nat.card_congr fourierShiftEquiv]
  change Nat.card (F × F) = 25
  simp only [Nat.card_prod, hF]

end LegendrePairs.Order25.Lines
