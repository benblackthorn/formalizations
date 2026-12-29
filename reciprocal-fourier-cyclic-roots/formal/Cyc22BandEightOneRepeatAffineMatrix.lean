module

import Cyc22Shared93Phase
public import Cyc22BandEightOneRepeatAffineZeroBridge

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits renaming root11 → primitive
open Legendre.Kary.Signed.C22PrimeNewton renaming F → K
open Cyc22.Shared93 renaming cut_pow → reduce_power

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open Matrix Polynomial
open scoped BigOperators
open AdjFold.Twelve (phase signal)
open ZeroRepeat (inverseEvaluationRoot)

noncomputable section

/-- Read the scaled character literally at the q-prime being used. -/
def AffinePhase (q q' : C22ProjectiveRoot) (y d : K) : Prop :=
  ∀ t : K, phase q' t = phase q ((y*d)*t)

theorem affinePhase_of_twelfth_power
    (q q' : C22ProjectiveRoot) (y d : K)
    (hp : q'.val^12 = (q.val^12)^((y*d).val)) : AffinePhase q q' y d := by
  intro t
  change (q'.val^12)^t.val = (q.val^12)^(((y*d)*t).val)
  rw [hp, ← pow_mul, ZMod.val_mul (y*d) t,
    reduce_power (primitive q).pow_eq_one]

private theorem phase_split (q q' : C22ProjectiveRoot) {y d : K}
    (hq : AffinePhase q q' y d) {x A B T : K}
    (hx : x = A+B+(y*d)*T) :
    phase q x = phase q A * phase q B * phase q' T := by
  rw [hq T, ← AdjFold.Twelve.phase_add, ← AdjFold.Twelve.phase_add, hx]

private theorem phase_three (q : C22ProjectiveRoot) (a b c : K) :
    phase q a * phase q b * phase q c = phase q (a+b+c) := by
  rw [← AdjFold.Twelve.phase_add, ← AdjFold.Twelve.phase_add]

private theorem signed_pair_ne (m a : K) (ha : a ≠ 0) :
    m+a*(-1) ≠ m+a*1 := by
  intro h
  have e : (-1 : K) = 1 := (affineKey m a ha).injective h
  exact (by decide : (-1 : K) ≠ 1) e

private theorem short_signal (q : C22ProjectiveRoot) {l r : K} (lr : l ≠ r)
    (h v : K) :
    signal q (shortBasis q l r h) v =
      phase q (r*h)*phase q (l*v)-phase q (l*h)*phase q (r*v) := by
  classical
  have trim : (∑ x ∈ ({l,r} : Finset K), shortBasis q l r h x*phase q (x*v)) =
      ∑ x : K, shortBasis q l r h x*phase q (x*v) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    simp [shortBasis,show x ≠ l from fun e => hx (by simp [e]),
      show x ≠ r from fun e => hx (by simp [e])]
  rw [signal,← trim,Finset.sum_insert (by simpa using lr),Finset.sum_singleton]
  simp [shortBasis,Ne.symm lr,sub_eq_add_neg]

/-- Row phase with negated product of the three scale parameters. -/
@[expose] def rowUnit (q : C22ProjectiveRoot) (y c z : K) : ℂ := phase q (-(y*c*z))
/-- Long-column phase cancelling translation and scaled displacement. -/
@[expose] def longUnit (q : C22ProjectiveRoot) (δ c d v : K) : ℂ :=
  phase q (-(δ*c+δ*d*v))
/-- Border phase at the repeated key with positive sign. -/
@[expose] def borderUnit (q : C22ProjectiveRoot) (δ c d h : K) : ℂ :=
  phase q (δ*c+δ*d*h)

theorem affine_long_entry (q q' : C22ProjectiveRoot) {y d : K}
    (hq : AffinePhase q q' y d) (δ c z v : K) :
    phase q (-((δ+y*z)*(c+d*v))) =
      rowUnit q y c z * longUnit q δ c d v * phase q' (-(z*v)) := by
  unfold rowUnit longUnit
  apply phase_split q q' hq
  ring

private theorem affine_short_entry (q q' : C22ProjectiveRoot) {y d : K}
    (hq : AffinePhase q q' y d) (hy : y ≠ 0) (δ c z h v : K) :
    signal q (shortBasis q (δ+y*(-1)) (δ+y*1) (c+d*h)) (c+d*v) *
        phase q (-((δ+y*z)*(c+d*v))) =
      rowUnit q y c z * borderUnit q δ c d h *
        (signal q' (shortBasis q' (-1) 1 h) v * phase q' (-(z*v))) := by
  rw [short_signal q (signed_pair_ne δ y hy),
    short_signal q' (by decide : (-1 : K) ≠ 1), sub_mul, sub_mul]
  have first :
      phase q ((δ+y*1)*(c+d*h)) * phase q ((δ+y*(-1))*(c+d*v)) *
          phase q (-((δ+y*z)*(c+d*v))) =
        rowUnit q y c z * borderUnit q δ c d h *
          (phase q' (1*h) * phase q' ((-1)*v) * phase q' (-(z*v))) := by
    rw [phase_three q, phase_three q']
    unfold rowUnit borderUnit
    apply phase_split q q' hq
    ring
  have second :
      phase q ((δ+y*(-1))*(c+d*h)) * phase q ((δ+y*1)*(c+d*v)) *
          phase q (-((δ+y*z)*(c+d*v))) =
        rowUnit q y c z * borderUnit q δ c d h *
          (phase q' ((-1)*h) * phase q' (1*v) * phase q' (-(z*v))) := by
    rw [phase_three q, phase_three q']
    unfold rowUnit borderUnit
    apply phase_split q q' hq
    ring
  rw [first,second]
  ring

private theorem affine_basis (q q' : C22ProjectiveRoot) {y d : K}
    (hq : AffinePhase q q' y d) (hy : y ≠ 0) (δ c z h : K) :
    shortBasis q (δ+y*(-1)) (δ+y*1) (c+d*h) (δ+y*z) =
      rowUnit q y c z * borderUnit q δ c d h * shortBasis q' (-1) 1 h z := by
  have iffL : δ+y*z = δ+y*(-1) ↔ z = -1 :=
    ⟨fun h => (affineKey δ y hy).injective h, fun h => congrArg (fun t => δ+y*t) h⟩
  have iffR : δ+y*z = δ+y*1 ↔ z = 1 :=
    ⟨fun h => (affineKey δ y hy).injective h, fun h => congrArg (fun t => δ+y*t) h⟩
  simp only [shortBasis, iffL, iffR]
  by_cases zl : z = -1
  · simp only [ite_eq_left zl]
    subst z
    unfold rowUnit borderUnit
    apply phase_split q q' hq
    ring
  · simp only [ite_eq_right zl]
    by_cases zr : z = 1
    · simp only [ite_eq_left zr, mul_neg]
      subst z
      congr 1
      unfold rowUnit borderUnit
      apply phase_split q q' hq
      ring
    · simp [zr]

private theorem affine_border_entry
    (q q' : C22ProjectiveRoot) {y d : K} (hq : AffinePhase q q' y d)
    (hy : y ≠ 0) (hd : d ≠ 0) (δ c h t : K)
    {Z H N Z' H' N' : Finset K} (z : ↥Z) (z' : ↥Z')
    (hz : z.val = δ+y*t) (ht : z'.val = t)
    (hN : N.erase (c+d*h) = {c+d*(-1),c+d*1})
    (hN' : N'.erase h = {-1,1}) :
    borderedEntry q Z H N (c+d*h) (δ+y*(-1)) (δ+y*1) z (.inr ()) =
      rowUnit q y c t * borderUnit q δ c d h *
        borderedEntry q' Z' H' N' h (-1) 1 z' (.inr ()) := by
  have n0 : c+d*(-1) ∉ ({c+d*1} : Finset K) := by
    simpa using signed_pair_ne c d hd
  have n1 : (-1 : K) ∉ ({1} : Finset K) := by decide
  simp only [borderedEntry, hz, ht, hN, hN', Finset.sum_insert n0,
    Finset.sum_insert n1, Finset.sum_singleton]
  rw [affine_basis q q' hq hy]
  simp only [mul_assoc (2 : ℂ)]
  rw [affine_short_entry q q' hq hy, affine_short_entry q q' hq hy]
  ring

/-- Exact signed matrix identity on the original row/column enumeration.
The row and column tags stay fixed; only their residue keys are mounted.
The two short/exclusive labels are ordered minus-one, plus-one. -/
theorem affine_bordered_matrix
    (q q' : C22ProjectiveRoot) {y d : K} (hq : AffinePhase q q' y d)
    (hy : y ≠ 0) (hd : d ≠ 0) (δ c h : K)
    {Z H N Z' H' N' : Finset K}
    (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H)
    (z' : Fin 5 ≃ ↥Z') (a' : Fin 4 ≃ ↥H')
    (hz : ∀ i, (z i).val = δ+y*(z' i).val)
    (ha : ∀ j, (a j).val = c+d*(a' j).val)
    (hN : N.erase (c+d*h) = {c+d*(-1),c+d*1})
    (hN' : N'.erase h = {-1,1}) :
    (fun i j => borderedEntry q Z H N (c+d*h) (δ+y*(-1)) (δ+y*1)
        (z i) (originalBorderOrder a j) : Matrix (Fin 5) (Fin 5) ℂ) =
      Matrix.diagonal (fun i => rowUnit q y c (z' i).val) *
        (Matrix.of fun i j : Fin 5 => borderedEntry q' Z' H' N' h (-1) 1
          (z' i) (originalBorderOrder a' j)) *
        Matrix.diagonal (Fin.lastCases (borderUnit q δ c d h)
          (fun j => longUnit q δ c d (a' j).val)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change borderedEntry q Z H N (c+d*h) (δ+y*(-1)) (δ+y*1) (z i) (.inr ()) =
      (rowUnit q y c (z' i).val * borderedEntry q' Z' H' N' h (-1) 1
        (z' i) (.inr ())) * borderUnit q δ c d h
    rw [affine_border_entry q q' hq hy hd δ c h _ (z i) (z' i) (hz i) rfl hN hN']
    ring
  · have order {D : Finset K} (b : Fin 4 ≃ ↥D) (t : Fin 4) :
        originalBorderOrder b t.castSucc = .inl (b t) := by
      have read (u : Fin 5) : originalBorderOrder b u =
          Fin.lastCases (.inr ()) (fun d => .inl (b d)) u := rfl
      rw [read, Fin.lastCases_castSucc]
    simp only [order, Fin.lastCases_castSucc, Matrix.of_apply]
    change phase q (-((z i).val*(a k).val)) =
      (rowUnit q y c (z' i).val * phase q' (-((z' i).val*(a' k).val))) *
        longUnit q δ c d (a' k).val
    rw [hz,ha,affine_long_entry q q' hq]
    ring

/-- Determinant-zero transport with the actual signed border, back at q. -/
theorem affine_bordered_zero_iff
    (q q' : C22ProjectiveRoot) {y d : K}
    (hq : AffinePhase q q' y d) (hy : y ≠ 0) (hd : d ≠ 0) (δ c h : K)
    {Z H N Z' H' N' : Finset K}
    (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H)
    (z' : Fin 5 ≃ ↥Z') (a' : Fin 4 ≃ ↥H')
    (hz : ∀ i, (z i).val = δ+y*(z' i).val)
    (ha : ∀ j, (a j).val = c+d*(a' j).val)
    (hN : N.erase (c+d*h) = {c+d*(-1),c+d*1})
    (hN' : N'.erase h = {-1,1}) :
    aeval (inverseEvaluationRoot q)
        (integralBordered N (c+d*h) (δ+y*(-1)) (δ+y*1) z a).det = 0 ↔
      aeval (inverseEvaluationRoot q) (integralBordered N' h (-1) 1 z' a').det = 0 := by
  refine integralBordered_zero_transport_of_diagonal q q' N N'
    (c+d*h) (δ+y*(-1)) (δ+y*1) h (-1) 1 (signed_pair_ne δ y hy)
    (by decide) z a z' a' _ _ ?_ ?_
    (affine_bordered_matrix q q' hq hy hd δ c h z a z' a' hz ha hN hN')
  · intro i
    exact AdjFold.Twelve.phase_ne q _
  · intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · exact AdjFold.Twelve.phase_ne q _
    · rw [Fin.lastCases_castSucc]
      exact AdjFold.Twelve.phase_ne q _

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
