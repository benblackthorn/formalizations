/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.MinorBoundCore
public import HadamardCount.Listing.Meter.TraceCapTime
import HadamardCount.Listing.Meter.TraceBound

/-!
# Time and space of the search on a principal submatrix

The pivot search runs the depth-first search on a principal submatrix of `G` with at most
`n` rows, with the clipped entry bound `E ≤ maxEntry G` as its finite entry bound. Its time
is bounded by the search factor `T` times `pivotTimePoly`. Space is bounded by
`pivotSpacePoly`. Both polynomials are in the sizes
and the bit length of `G` itself. `minor_space` bounds the space. `minor_time_charge` turns
a time bound in the sizes of the submatrix into one in those of `G`, and
`minor_perRowTime`, `minor_finiteTime` and `minor_traceTime` bound the time under the
per-row cap, for signs and ternary entries, and under the trace bound, from `perRowTime`,
`finiteTime` and `traceTime`.
-/

public section

namespace HadamardCount.Listing
open Instructions

/-- Polynomial time factor in `(m, n, b)` bounding the search on a principal submatrix of `G`. -/
@[expose] def pivotTimePoly (m n b : ℕ) := timePolynomial (m+n) n b + 4*(b+1)^2
/-- Polynomial bit-space bound in `(m, n, b)` for the search on a principal submatrix of `G`. -/
@[expose] def pivotSpacePoly (m n b : ℕ) := b + spacePolynomial (m+n) n b

theorem pivotTimePoly_poly : Polynomial3 pivotTimePoly :=
  (timePolynomial_poly.subst (Polynomial3.first.add .second) .second .third).add
    ((Polynomial3.const 4).mul ((Polynomial3.third.add (.const 1)).pow 2))

theorem pivotSpacePoly_poly : Polynomial3 pivotSpacePoly :=
  Polynomial3.third.add (spacePolynomial_poly.subst (Polynomial3.first.add .second) .second .third)

/-- A bound `T * timePolynomial + 4 (boundBits (some E) + 1)^2` on the search of a principal
submatrix with at most `n` rows becomes `T * pivotTimePoly m n (gramBits G)` when `T ≥ 1`. -/
theorem minor_time_charge {m n r : ℕ} (D : Alphabet) (G : ZMat m m) (e : Fin r → Fin m)
    (E : ℕ) (hr : r≤n) (hE : E≤maxEntry G) {T : ℝ} (hT : 1≤T)
    (h : (bitTime n D (some E) (G.submatrix e e):ℝ) ≤
      T*(timePolynomial r n (gramBits (G.submatrix e e)):ℝ)+
      4*((boundBits (some E):ℝ)+1)^2) :
    (bitTime n D (some E) (G.submatrix e e):ℝ) ≤ T*(pivotTimePoly m n (gramBits G):ℝ) := by
  let b := gramBits G
  have hpc : timePolynomial r n (gramBits (G.submatrix e e)) ≤ timePolynomial (m+n) n b :=
    timePolynomial_poly.mono (by omega) le_rfl (minor_gramBits G e)
  have hb : (boundBits (some E):ℝ) ≤ (b:ℝ) := by exact_mod_cast minor_boundBits G hE
  have hpc' : (timePolynomial r n (gramBits (G.submatrix e e)):ℝ) ≤
    (timePolynomial (m+n) n b:ℝ) := by exact_mod_cast hpc
  have hc : 4*((boundBits (some E):ℝ)+1)^2 ≤ T*(4*((b:ℝ)+1)^2) := by
    calc _ ≤ 4*((b:ℝ)+1)^2 := by gcongr
         _ ≤ _ := le_mul_of_one_le_left (by positivity) hT
  apply h.trans
  calc _ ≤ T*(timePolynomial (m+n) n b:ℝ)+T*(4*((b:ℝ)+1)^2) :=
          add_le_add (mul_le_mul_of_nonneg_left hpc' (zero_le_one.trans hT)) hc
       _ = _ := by unfold pivotTimePoly; push_cast; dsimp [b]; ring

theorem minor_space {m n r : ℕ} (D : Alphabet) (G : ZMat m m) (e : Fin r → Fin m) (E : ℕ)
    (hr : r≤n) (hE : E≤maxEntry G) :
    storageBits n D (some E) (G.submatrix e e) ≤ pivotSpacePoly m n (gramBits G) := by
  apply (polynomial_space n D (some E) (G.submatrix e e)).trans
  exact Nat.add_le_add (minor_boundBits G hE)
    (spacePolynomial_poly.mono (by omega) le_rfl (minor_gramBits G e))

theorem minor_perRowTime (hs : Counting.MultiscalePerRowBound) (K : ℝ) (hk : 1≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ {m n r : ℕ} (D : Alphabet) (G : ZMat m m) (e :
      Fin r → Fin m) (E : ℕ),
      r≤n → E≤maxEntry G → PerRowCap n G K →
      (bitTime n D (some E) (G.submatrix e e):ℝ) ≤
        Real.exp (C*perRowRate n)*(pivotTimePoly m n (gramBits G):ℝ) := by
  obtain ⟨C,hC,H⟩ := perRowTime hs K hk
  refine ⟨C,hC,?_⟩; intro m n r D G e E hr hE hcap
  apply minor_time_charge D G e E hr hE (Real.one_le_exp (mul_nonneg hC.le (perRowRate_nonneg n)))
  exact H D (some E) (G.submatrix e e) (fun i => hcap (e i))

theorem minor_finiteTime (hs : Counting.MultiscalePerRowBound) :
    ∃ C : ℝ, 0<C ∧ ∀ {m n r : ℕ} (D : Alphabet) (G : ZMat m m) (e : Fin r → Fin m) (E : ℕ),
      (D = .sign ∨ D = .ternary) → r≤n → E≤maxEntry G →
      (bitTime n D (some E) (G.submatrix e e):ℝ) ≤
        Real.exp (C*perRowRate n)*(pivotTimePoly m n (gramBits G):ℝ) := by
  obtain ⟨C,hC,H⟩ := finiteTime hs
  refine ⟨C,hC,?_⟩; intro m n r D G e E hD hr hE
  apply minor_time_charge D G e E hr hE (Real.one_le_exp (mul_nonneg hC.le (perRowRate_nonneg n)))
  exact H D (some E) (G.submatrix e e) hD

theorem minor_traceTime (hs : Counting.MultiscalePerRowBound)
    (ht : Counting.SingleScaleTraceCapBound) (K : ℝ) (hk : 1≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ {m n r : ℕ} (D : Alphabet) (G : ZMat m m) (e :
      Fin r → Fin m) (E : ℕ),
      r≤n → E≤maxEntry G → Function.Injective e → (∀ i, 0≤G i i) →
      ((Matrix.trace G:ℤ):ℝ)≤K^2*(n:ℝ)^2 →
      (bitTime n D (some E) (G.submatrix e e):ℝ) ≤
        Real.exp (C*Counting.singleScaleTraceCapRate n)*(pivotTimePoly m n (gramBits G):ℝ) := by
  obtain ⟨C,hC,H⟩ := traceTime hs ht K hk
  refine ⟨C,hC,?_⟩; intro m n r D G e E hr hE he hd hcap
  apply minor_time_charge D G e E hr hE
    (Real.one_le_exp (mul_nonneg hC.le (traceCapRate_nonneg n)))
  exact H D (some E) (G.submatrix e e)
    ((Int.cast_le.mpr (principal_trace_le G e he hd)).trans hcap)

end HadamardCount.Listing
