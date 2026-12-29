module

public import Cyc22PaleyBandEightHighOrigin
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open BandSeven.Parity

/-- The test is a constant term on the four old formal frames.
It is independent of either nonzero scale, both placements and q. -/
theorem origin_guard (t : Kind) :
    qc (panel t) = 0 ↔ t = .fifth := by
  simp only [qc,panel,Panel.move,Panel.centre,Panel.total,Kind.frame]
  cases t <;> decide

theorem nonzero_frame (i : Index) (hi : i.1 = 0) :
    0 ∉ code i ↔ frameType i ≠ .fifth := by
  have he : 0 ∈ code i ↔ 0 ∈ (panel (frameType i)).points := by
    rw [index_image]
    constructor
    · intro h
      obtain ⟨x,hx,hz⟩ := Finset.mem_image.mp h
      rw [putBack,hi,zero_add] at hz
      have hx₀ := (mul_eq_zero.mp hz).resolve_left (stepAt_ne i)
      exact hx₀ ▸ hx
    · intro h
      exact Finset.mem_image.mpr ⟨0,h,by rw [putBack,hi,mul_zero,add_zero]⟩
  apply not_congr
  rw [he,← panel_root]
  simp only [weight,zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_add,origin_guard]

/-- Frame index for the flat family with a Boolean choice. -/
@[expose] def flat (b : Bool) (i : Fin 5) : Index := (0,.inl (b,i))
/-- Frame index for the oblique family with fixed orientation. -/
@[expose] def oblique (i : Fin 10) : Index := (0,.inr (false,i))

theorem flat_mirror (b : Bool) (i : Fin 5) : Mirror (frameType (flat b i)) := by
  cases b <;> simp [Mirror,frameType,flat,symKind]

theorem flat_clear (b : Bool) (i : Fin 5) : 0 ∉ code (flat b i) := by
  rw [nonzero_frame (flat b i) rfl]
  cases b <;> simp [frameType,flat,symKind]

theorem oblique_clear (i : Fin 10) : 0 ∉ code (oblique i) := by
  rw [nonzero_frame (oblique i) rfl]
  simp [frameType,oblique,skewKind]

theorem oblique_not_mirror (i : Fin 10) : ¬ Mirror (frameType (oblique i)) := by
  simp [Mirror,frameType,oblique,skewKind]

theorem code_cases {i : Index} (hs : i.1 = 0) (hz : 0 ∉ code i) :
    (∃ b n, i = flat b n) ∨ (∃ n, i = oblique n) := by
  have h := (nonzero_frame i hs).mp hz
  rcases i with ⟨z,g⟩
  change z = 0 at hs
  subst z
  rcases g with ⟨b,n⟩|⟨b,n⟩
  · exact .inl ⟨b,n,rfl⟩
  · cases b
    · exact .inr ⟨n,rfl⟩
    · exact (h rfl).elim

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
