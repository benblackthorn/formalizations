module

public import BHKarlssonStatement

import BHKarlssonVelocity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star

public section

noncomputable section

namespace BHKarlsson

open Filter
open BHPrintedPair.P8 (base atFirst)
open scoped Topology ComplexConjugate

variable {c : Bool} {F : Point → Seed} {v : Point} {X : Matrix (Fin 6) (Fin 6) ℝ}

private theorem weighted_rows (h0 : F 0 = base) (hm : ∀ᶠ t in 𝓝 0, Marked c (F t))
    (d : Velocity F v X) : X ∈ BHPrintedPair.P8.rows Complex.ofRealHom base := by
  intro i k ne
  let z (j : Fin 6) := base i j * conj (base k j) *
    (Complex.ofRealHom (X i j) - Complex.ofRealHom (X k j))
  have eq (j : Fin 6) :
      HasDerivAt (fun t : ℝ => F (t • v) i j * conj (F (t • v) k j)) (Complex.I * z j) 0 := by
    apply ((d i j).mul (d k j).star).congr_deriv
    simp only [Complex.star_def, zero_smul, h0, z, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.ofRealHom_eq_coe]
    ring
  have total : HasDerivAt (fun t : ℝ => ∑ j, F (t • v) i j * conj (F (t • v) k j))
      (Complex.I * ∑ j, z j) 0 := by
    rw [Finset.mul_sum]
    exact HasDerivAt.fun_sum fun j _ => eq j
  have h := deriv_zero total ((along_marked hm v).mono fun _ m => m.1.2.2 i k ne)
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

private theorem fixed {i j : Fin 6} (h0 : F 0 = base) (hm : ∀ᶠ t in 𝓝 0, Marked c (F t))
    (d : Velocity F v X) (h : ∀ H, Marked c H → H i j = 1) : X i j = 0 := by
  have z := deriv_zero (d i j) ((along_marked hm v).mono fun _ m => h _ m)
  have b : base i j = 1 := h _ (h0 ▸ hm.self_of_nhds)
  simpa [b, Complex.I_ne_zero] using z

private theorem pair_sum {H : Seed} (m : Marked c H) :
    H 1 (if c then 1 else 0) + H 1 4 = 0 := by
  have e := (m.2.2.2 0 (if c then 1 else 0)).2.2 1 0 (by decide)
  rw [Fin.sum_univ_two] at e
  cases c <;> simpa [tile, rowOrder, colOrder, slot, m.2.2.1] using e

private theorem fixed_pair (h0 : F 0 = base) (hm : ∀ᶠ t in 𝓝 0, Marked c (F t))
    (d : Velocity F v X) : X 1 (if c then 1 else 0) = X 1 4 := by
  let j : Fin 6 := if c then 1 else 0
  have z := deriv_zero ((d 1 j).add (d 1 4))
    ((along_marked hm v).mono fun _ m => pair_sum m)
  have m : Marked c base := h0 ▸ hm.self_of_nhds
  have b : base 1 j = -base 1 4 := eq_neg_of_add_eq_zero_left (pair_sum m)
  have nz : base 1 4 ≠ 0 := by
    have e : base 1 4 * conj (base 1 4) = 1 := m.1.1 1 4
    exact left_ne_zero_of_mul_eq_one e
  rw [b, mul_neg, neg_mul, neg_add_eq_zero] at z
  exact Complex.ofReal_injective (mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero nz) z)

theorem velocity_tangent (h0 : F 0 = base) (hm : ∀ᶠ t in 𝓝 0, Marked c (F t))
    (d : Velocity F v X) : X ∈ atFirst Complex.ofRealHom base 0 ∧ Plane c X := by
  have col (i : Fin 6) : X i 0 = 0 := fixed h0 hm d (fun _ m => m.2.1 i)
  have row (j : Fin 6) : X 0 j = 0 := fixed h0 hm d (fun _ m => m.2.2.1 j)
  refine ⟨⟨weighted_rows h0 hm d, col, row⟩, ?_⟩
  have e := fixed_pair h0 hm d
  cases c
  · exact e.symm.trans (col 1)
  · exact e

end BHKarlsson
end
