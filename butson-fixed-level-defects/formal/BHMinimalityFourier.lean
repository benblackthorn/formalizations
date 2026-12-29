module

public import BHMainExceptionalPhase

public import BHMinimalityStatement
import BHMinimalityTransport
import BHT10PrimeLine
import BHT11DirectDot
import BHMainExceptionalSpaces
import Mathlib.LinearAlgebra.Dimension.Finite

public section

noncomputable section

namespace BHMinimality

open BHT11Amplify (rational)
open BHMain.Exceptional
open BHT11Prime.MarkCut
open BHT10.Fourier
open BHPrintedPair.P8 (positive)
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

private theorem additive (X : Matrix (ZMod p) (ZMod p) ℝ)
    (hx : X ∈ space Complex.ofRealHom (fourier p (positive p))) :
    strip (fun a j => X a j) := by
  apply (modes_strip _).mp
  intro a b ne
  apply sub_eq_zero.mp
  rw [wave, wave, ft, ft, ← Finset.sum_sub_distrib]
  change Ordered _ _ X at hx
  refine Eq.trans ?_ (hx a b ne)
  apply Finset.sum_congr rfl
  intro j _
  change mark (j * (a - b)) * (X a j : ℂ) - mark (j * (a - b)) * (X b j : ℂ) =
    mark (a * j) * conj (mark (b * j)) * ((X a j : ℂ) - (X b j : ℂ))
  rw [mark_conj, ← mark_add, show a * j + -(b * j) = j * (a - b) by ring, ← mul_sub]

private theorem vanish (a b : ZMod p) :
    held Complex.ofRealHom (fourier p (positive p)) a b = 0 := by
  have zero : marked (space Complex.ofRealHom (fourier p (positive p))) a b = ⊥ := by
    apply eq_bot_iff.mpr
    intro X hx
    obtain ⟨hh, hr, hc⟩ := (mem_marked _ _ _ _).mp hx
    have hs := additive X hh
    change ∀ i j, X i j = X i 0 + (X 0 j - X 0 0) at hs
    rw [Submodule.mem_bot]
    apply Matrix.ext
    intro i j
    calc
      X i j = X i b + X a j - X a b := by rw [hs i j, hs i b, hs a j, hs a b]; ring
      _ = (0 : Matrix (ZMod p) (ZMod p) ℝ) i j := by simp [hc, hr]
  rw [held, zero]
  simp

theorem prime_vanish : primeFourier := by
  intro p hp a b
  have hh := fourier_hadamard (primitive p)
  have h := BHT11Direct.Small.scalar_lower (fourier p (positive p))
  unfold rational at h
  rw [cut_full _ _ hh a b, cut_full _ _ hh a b, vanish, Nat.add_zero] at h
  rw [cut_rank, cut_rank]
  change held Complex.ofRealHom (fourier p (positive p)) a b = 0 ∧
    held (Rat.castHom ℂ) (fourier p (positive p)) a b = 0
  exact ⟨vanish a b, by omega⟩

theorem prime_equal (p : ℕ) [Fact p.Prime] : EqualRanks (fourier p (positive p)) := by
  have hh := fourier_hadamard (primitive p)
  obtain ⟨hr, hq⟩ := prime_vanish p 0 0
  rw [cut_rank] at hr hq
  change held Complex.ofRealHom (fourier p (positive p)) 0 0 = 0 at hr
  change held (Rat.castHom ℂ) (fourier p (positive p)) 0 0 = 0 at hq
  apply of_full hh
  rw [rational, cut_full _ _ hh 0 0, cut_full _ _ hh 0 0, hr, hq]

end BHMinimality
end
