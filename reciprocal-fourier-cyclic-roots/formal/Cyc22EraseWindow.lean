module

public import Cyc22EraseFibre
public import Cyc22EraseOrthogonal

public section

/- One original ordered point. The residue and the local-unit rule
   refer to the same moving local algebra. Supplying only the value
   of a reciprocal in the residue field would not be sufficient. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- Marked local family with deformation, radial, position and dependence coordinates. -/
structure GermData (R : Type) [CommRing R] [Algebra ℂ R] (q : ℂ)
    (k : Finset G × Finset G) (h w : G → ℂ) where
  /-- Deformation parameter whose zero defines the special fibre. -/
  s : R
  /-- Radial element vanishing at the marked point. -/
  r : R
  /-- Complex point of the parameter fibre selecting the germ. -/
  p : Fibre s →ₐ[ℂ] ℂ
  /-- Position coordinates lifting the reference Fourier vector. -/
  X : G → R
  /-- Time dependence coordinates lifting the reference signal. -/
  D : G → R
  /-- Frequency dependence coordinates lifting the normalized reflected signal. -/
  U : G → R
  /-- Complex perturbation coefficients on the time indices. -/
  μ : G → ℂ
  /-- Complex perturbation coefficients on the frequency indices. -/
  ν : G → ℂ
  unit : ∀ z : R, p (specialize s z) ≠ 0 → ∃ v : R, z*v = 1
  markedR : p (specialize s r) = 0
  markedX : ∀ i, p (specialize s (X i)) = wave q w i
  markedD : ∀ i, p (specialize s (D i)) = h i
  markedU : ∀ j, p (specialize s (U j)) = -(wave q h (-j)) / 22
  reference : fwd q (wave q w) = wave q (wave q w)
  timeSet : ∀ i, wave q w i = 0 ↔ i ∈ k.1
  freqSet : ∀ j, wave q (wave q w) j = 0 ↔ j ∈ freqZeros k.2
  timeRow : ∀ i, X i * D i = r*(1 + s*algebraMap ℂ R (μ i))
  freqRow : ∀ j, fwd q X j * U j = r*(-1 + s*algebraMap ℂ R (ν j))
  annihilate : ∀ i, D i + dual q U i = 0

/-- Germ data with site sets supplied by a live roster entry. -/
abbrev Germ (R : Type) [CommRing R] [Algebra ℂ R] (q : ℂ)
    (k : ↥(roster q)) (h w : G → ℂ) := GermData R q k.val h w

variable {q : ℂ} {k : ↥(roster q)} {h w : G → ℂ}

theorem Germ.markedY (m : Germ R q k h w) (j : G) :
    m.p (specialize m.s (fwd q m.X j)) = wave q (wave q w) j := by
  let φ := m.p.comp (specialize m.s)
  have x : φ ∘ m.X = wave q w := funext m.markedX
  have y := fwd_map φ q m.X
  rw [x,m.reference] at y
  exact congrFun y j

end Cyc22.LengthInterface.Erasure.Moving
end
