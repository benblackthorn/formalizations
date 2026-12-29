module

public import Cyc22EraseJets
public import Cyc22EraseWindow
public import Cyc22EraseFibre

public section

/- Split the actual Radial witness at the very same ordered mark.
   The two kernel facts below are explicit; no identification of
   the Lines definition with these facts is made. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- First site set of a live roster entry. -/
abbrev A (q : ℂ) (k : ↥(roster q)) := k.val.1
/-- Reflected frequency complement of a live roster entry. -/
abbrev B (q : ℂ) (k : ↥(roster q)) := freqZeros k.val.2
/-- Negated normalized reflected transform of the time dependence. -/
abbrev u0 (q : ℂ) (h : G → ℂ) (j : G) := -(wave q h (-j)) / 22

/-- Exact support lines, reciprocal equations and a nonzero radial expression. -/
@[expose] def radialData (q : ℂ) (k : ↥(roster q)) (h w a : G → ℂ) : Prop :=
  Lines q k.val.1 k.val.2 h w ∧
  (∀ i ∈ A q k, h i * a i = 1) ∧
  (∀ j ∈ B q k, u0 q h j * wave q a j = -1) ∧
  (-(∑ i ∈ (A q k)ᶜ, a i / wave q w i) +
    ∑ j ∈ (B q k)ᶜ, wave q a j / wave q (wave q w) j) ≠ 0

theorem radial_iff (q : ℂ) (k : ↥(roster q)) :
    Radial q k.val.1 k.val.2 ↔ ∃ h w a : G → ℂ, radialData q k h w a := Iff.rfl

/-- One-dimensional descriptions of the primal and supported dual solutions. -/
structure Kernels (q : ℂ) (k : ↥(roster q)) (h w : G → ℂ) : Prop where
  primal : ∀ v : G → ℂ,
    (∀ i ∈ A q k, v i = 0) → (∀ j ∈ B q k, fwd q v j = 0) →
      ∃ c : ℂ, ∀ i, v i = c * wave q w i
  secondary : ∀ d b : G → ℂ,
    (∀ i, d i + dual q b i = 0) →
    (∀ i ∈ (A q k)ᶜ, d i = 0) → (∀ j ∈ (B q k)ᶜ, b j = 0) →
      ∃ c : ℂ, (∀ i, d i = c*h i) ∧ ∀ j, b j = c*u0 q h j

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

/-- Position vector specialized to the parameter fibre. -/
abbrev Germ.primal (m : Germ R q k h w) := specialize m.s ∘ m.X
/-- Fourier transform of the specialized position vector. -/
abbrev Germ.freq (m : Germ R q k h w) := fwd q m.primal
/-- Time dependence coefficients specialized to the parameter fibre. -/
abbrev Germ.timeDual (m : Germ R q k h w) := specialize m.s ∘ m.D
/-- Frequency dependence coefficients specialized to the parameter fibre. -/
abbrev Germ.freqDual (m : Germ R q k h w) := specialize m.s ∘ m.U
/-- Radial coordinate specialized to the parameter fibre. -/
abbrev Germ.rad (m : Germ R q k h w) := specialize m.s m.r

theorem Germ.valueX (m : Germ R q k h w) (i : G) :
    m.p (m.primal i) = wave q w i := m.markedX i

theorem Germ.valueY (m : Germ R q k h w) (j : G) :
    m.p (m.freq j) = wave q (wave q w) j := by
  change m.p (fwd q (specialize m.s ∘ m.X) j) = _
  rw [← fwd_map]
  exact m.markedY j

theorem Germ.time_eq (m : Germ R q k h w) (i : G) :
    m.primal i * m.timeDual i = m.rad := by
  have e := congrArg (specialize m.s) (m.timeRow i)
  simp only [map_mul,map_add,map_one,parameter_zero,zero_mul,add_zero,mul_one] at e
  exact e

theorem Germ.freq_eq (m : Germ R q k h w) (j : G) :
    m.freq j * m.freqDual j = -m.rad := by
  have e := congrArg (specialize m.s) (m.freqRow j)
  simp only [map_mul,map_add,map_neg,map_one,parameter_zero,zero_mul,add_zero,
    mul_neg,mul_one] at e
  change fwd q (specialize m.s ∘ m.X) j * _ = _
  rw [← fwd_map]
  exact e

theorem Germ.dual_eq (m : Germ R q k h w) (i : G) :
    m.timeDual i + dual q m.freqDual i = 0 := by
  have e := congrArg (specialize m.s) (m.annihilate i)
  simp only [dual,map_add,map_sum,map_mul,(specialize m.s).commutes,map_zero] at e
  exact e

end Cyc22.LengthInterface.Erasure.Moving
end
