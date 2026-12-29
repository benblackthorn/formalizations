module

public import Cyc22PaleyBandSevenParityEliminate
public import Cyc22PaleyBandSevenParityCover
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

variable {K : Type*} [Field K] [CharP K 2]

/-- An actual nonzero right kernel vector on the selected columns. -/
abbrev Failure (w : Wave K) (R S : Keys) (l : F) : Prop :=
  ∃ f : F → K, (∃ y ∈ S, f y ≠ 0) ∧
    ∀ r ∈ R, (∑ y ∈ S, f y * w.cell (l*r*y)) = 0

/-- Translated signal modulated by a scaled wave. -/
@[expose] def rescale (w : Wave K) (l b c : F) (f : F → K) (x : F) :=
  f (c+1*x) * w.cell (l*b*(c+1*x))

omit [CharP K 2] in
theorem moved_entry (w : Wave K) (l b a c x : F) (n : ℕ) (f : F → K) :
    f (c+1*x) * w.cell (l*(b+a*(n : F))*(c+1*x)) =
    w.cell (l*a*(n : F)*c) * (rescale w l b c f x * tone w (l*a) x ^ n) := by
  have he : l*(b+a*(n : F))*(c+1*x) =
      l*a*(n : F)*c + (l*b*(c+1*x) + (n : F)*(l*a*x)) := by ring
  rw [he,w.add,w.add,wave_scale,tone,rescale]
  ring

omit [CharP K 2] in
theorem moved_sum (w : Wave K) (l b a c : F) (p : Panel) (n : ℕ) (f : F → K)
    (h : (∑ y ∈ (p.move c 1 one_ne_zero).points,
      f y * w.cell (l*(b+a*(n : F))*y)) = 0) :
    traceAt p.points (tone w (l*a)) (rescale w l b c f) n = 0 := by
  rw [Panel.points_move,Finset.sum_image (affine_inj one_ne_zero c).injOn] at h
  simp only [moved_entry] at h
  rw [← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (wave_ne w _)

omit [CharP K 2] in
theorem move_to_frame (w : Wave K) (l b a c : F) (ha : a ≠ 0) (t : Kind) (p : Panel)
    (h : Failure w (t.frame.move b a ha).points (p.move c 1 one_ne_zero).points l) :
    Dead w (l*a) p t := by
  obtain ⟨f,⟨y,hy,hf⟩,h⟩ := h
  rw [Panel.points_move] at hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  refine ⟨rescale w l b c f,⟨x,hx,mul_ne_zero hf (wave_ne w _)⟩,?_,?_,?_,?_⟩
  · apply moved_sum
    rw [Nat.cast_zero]
    exact h _ ((Panel.mem _ _).mpr (.inl rfl))
  · apply moved_sum
    rw [Nat.cast_one]
    exact h _ ((Panel.mem _ _).mpr (.inr (.inl rfl)))
  · exact moved_sum w l b a c p t.u f (h _ ((Panel.mem _ _).mpr (.inr (.inr (.inl rfl)))))
  · exact moved_sum w l b a c p t.v f (h _ ((Panel.mem _ _).mpr (.inr (.inr (.inr rfl)))))

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
