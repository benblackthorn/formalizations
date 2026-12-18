module

public import ConductorDescent.Applications.ProgressionDigits
import ConductorDescent.Applications.ProgressionShifts
import ConductorDescent.Applications.MixedCharacters
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Excluding the six progression classes

In the first order the two label steps are 1 and 7. In the other
order the companion step is 49, equal to −1 modulo 25, so that
its time displacement is negated. The two resulting displacement
equations are incompatible at length twenty-nine.
-/

public section

namespace ConductorDescent

open Progression

theorem SplitPair.exchange {G : Type*} [Group G] {r : ℕ} {A B : G → ℂ}
    (hp : SplitPair r A B) : SplitPair r B A := by
  refine ⟨hp.2.1, hp.1, hp.2.2.2.1, hp.2.2.1, fun t ht => ?_⟩
  obtain ⟨c, hc, f, hf⟩ := hp.2.2.2.2 t ht
  refine ⟨c, hc, f.trans (Equiv.sumComm _ _), fun i z => ?_⟩
  rw [← hf]
  change correctedList B A t (Equiv.sumComm _ _ (f (i, z))) = _
  cases f (i, z) <;> rfl

/-- The two supports exclude every choice of the two repeated labels. -/
theorem no_progressions {A B : CyclicTime 29 → ℂ} {ζ : ℂ} (hp : SplitPair 6 A B)
    (hζ : IsPrimitiveRoot ζ 25)
    (ha : rowLabels 5 A = ({0, 1, 2, 23, 24} : Finset (Fin 25)).image (SharpData.phase ζ))
    (hb : rowLabels 5 B = ({0, 7, 11, 14, 18} : Finset (Fin 25)).image (SharpData.phase ζ)) :
    False := by
  have : NeZero (↑(29 : ℕ) : ZMod 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot
    (AlgebraicClosure (ZMod 5)) 29
  have h₁ : OnAxis A ζ 1 := by
    rw [OnAxis, ha, show axis 1 = {0, 1, 2, 23, 24} by decide]
  have h₂ : OnAxis B ζ 7 := by
    rw [OnAxis, hb, show axis 7 = {0, 7, 11, 14, 18} by decide]
  have h₃ : OnAxis A ζ (7 * 7) := by
    rw [OnAxis, ha, show axis (7 * 7) = {0, 1, 2, 23, 24} by decide]
  obtain ⟨τ, ht, hx⟩ := outer_shift hp hζ h₁ h₂ (Or.inl rfl) hω
  obtain ⟨σ, hu, hy⟩ := outer_shift hp.exchange hζ h₂ h₃ (Or.inr rfl) hω
  have h := relative_shift hp hζ h₁ h₂ (Or.inl rfl) hω ht hu hx hy
  have hr : Shift A ζ (2 * (7 * 7)) (-τ) := hx.reverse
  exact incompatible ht h (relative_shift hp.exchange hζ h₂ h₃ (Or.inr rfl)
    hω hu (neg_ne_zero.mpr ht) hy hr)

end ConductorDescent
