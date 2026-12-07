/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.Listing.Meter.TraceBound
public import HadamardCount.Listing.Meter.ListingRates
public import HadamardCount.Listing.Meter.Resources
public import HadamardCount.Listing.Meter.SizePolynomial

/-!
# Time of the depth-first search from the prefix counts

`timePolynomial m n b` bounds, at the width `W = wordBits m n b`, the setup and `m + 1`
times the word instructions charged at one visited prefix; `timePolynomial_poly` and
`spacePolynomial_poly` show that it and `spacePolynomial` are polynomials.
Suppose that at most `N` prefixes pass at each depth below `m`, and that `T ≥ 1`
and `(2E+1)^n N ≤ T` for the clipped entry bound `E`. Then `time_of_product` bounds
the search time by `T * timePolynomial m n (gramBits G) + 4 (boundBits B + 1)^2`.
`time_zero_columns` gives the bound for zero columns with any `T ≥ 1`. `perRowTime` gives
the time bound under the per-row cap from Theorem 3.1 on every input.
-/

public section

namespace HadamardCount.Listing
open Instructions

/-- Polynomial bit-time factor in `(m, n, b)` bounding the setup and `m + 1` times
`localWork m m n`. -/
@[expose] def timePolynomial (m n b : ℕ) : ℕ :=
  (6*m*m+5*n+4*m+40)*(wordBits m n b+1)^2 + (wordBits m n b+1)^2*(localWork m m n)*(1+m)

theorem timePolynomial_poly : Polynomial3 timePolynomial := by
  have : IsPolynomial3 wordBits := by
    unfold wordBits coreWidth; exact inferInstance
  have : IsPolynomial3 (fun m n _ => coordWork m n) := by
    unfold coordWork; exact inferInstance
  have : IsPolynomial3 (fun m n _ => localWork m m n) := by
    unfold localWork nodeWork outputWork coordinateChecks pairChecks letterWork dotWork
    exact inferInstance
  unfold timePolynomial
  exact polynomial3_of_inst

theorem spacePolynomial_poly : Polynomial3 spacePolynomial := by
  unfold spacePolynomial stackFrameMax wordBits coreWidth localWork nodeWork outputWork
    coordinateChecks pairChecks
    letterWork dotWork coordWork
  exact polynomial3_of_inst

theorem time_of_product {m n : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {N T : ℝ} (hT : 1≤T)
    (hN : ∀ j < m, ((prefixes (clippedBound D B G) n D G j).length : ℝ) ≤ N)
    (hprod : ((((radix (clippedBound D B G))^n : ℕ):ℝ)*N)≤T) :
    (bitTime n D B G:ℝ) ≤ T*(timePolynomial m n (gramBits G):ℝ) + 4*((boundBits B:ℝ)+1)^2 :=
      by
  let q := (radix (clippedBound D B G))^n
  let W : ℝ := (wordBits m n (gramBits G)+1 : ℕ)
  let w : ℝ := localWork m m n
  have h := bounded_time_of_width n D B G N hN
  have ht : 1+(q:ℝ)*(m:ℝ)*N ≤ T*(1+m) := by
    dsimp [q]; nlinarith [mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg (α:=ℝ) m)]
  let a : ℝ := (6*m*m+5*n+4*m+40:ℕ)
  have hw : 0≤W^2*w := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have h0 : a*W^2 ≤ T*(a*W^2) := le_mul_of_one_le_left (by positivity) hT
  calc
    _ ≤ ((a*W^2 + 4*((boundBits B:ℝ)+1)^2) + W^2*w*(1+(q:ℝ)*(m:ℝ)*N)) := by
        simpa only [setupWork, Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
          Nat.cast_one,q,a,W,w] using h
    _ ≤ _ := by
      unfold timePolynomial
      have hcast : (timePolynomial m n (gramBits G):ℝ) = a*W^2+W^2*w*(1+m) := by
        unfold timePolynomial; dsimp [a,W,w]; push_cast; ring
      change _ ≤ T*(timePolynomial m n (gramBits G):ℝ)+_
      rw [hcast]
      nlinarith [mul_le_mul_of_nonneg_left ht hw]

/-- With no column at most one prefix passes at each depth and a row has one code, so the
time of the search is at most `T * timePolynomial m 0 (gramBits G) + 4 (boundBits B + 1)^2`
for every `T ≥ 1`. -/
theorem time_zero_columns {m : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {T : ℝ} (hT : 1≤T) :
    (bitTime 0 D B G:ℝ) ≤ T*(timePolynomial m 0 (gramBits G):ℝ)+4*((boundBits B:ℝ)+1)^2 := by
  apply time_of_product D B G (N:=1) hT
  · intro j hj; exact widths_zero m j (clippedBound D B G) hj.le D G
  · simpa using hT

theorem maxDiag_le_real {m : ℕ} (G : ZMat m m) {U : ℝ} (hu : 0≤U)
    (h : ∀ i, (G i i:ℝ) ≤ U) : (maxDiag G:ℝ) ≤ U := by
  apply le_trans _ (Nat.floor_le hu)
  apply Nat.cast_le.mpr
  apply Finset.sup_le
  intro i _
  apply Nat.le_floor
  specialize h i
  cases he : G i i with
  | ofNat a => simpa [he] using h
  | negSucc a => simpa using hu

theorem clippedBound_le_maxDiag {m : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    clippedBound D B G ≤ maxDiag G := by
  apply (clippedBound_le_clip D B G).trans
  cases B <;> simp [clip]

theorem perRowTime (hs : Counting.MultiscalePerRowBound) (K : ℝ) (hK : 1≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ {m n : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m),
      PerRowCap n G K → (bitTime n D B G:ℝ) ≤
        Real.exp (C*perRowRate n)*(timePolynomial m n (gramBits G):ℝ) +
        4*((boundBits B:ℝ)+1)^2 := by
  obtain ⟨c,hc,H⟩ := widths_perRow hs K hK
  obtain ⟨d,hd,F⟩ := row_scans_perRow K hK
  refine ⟨d+c,add_pos hd hc,?_⟩
  intro m n D B G hcap
  have hT := Real.one_le_exp (mul_nonneg (add_pos hd hc).le (perRowRate_nonneg n))
  by_cases hz : n=0
  · subst n; exact time_zero_columns D B G hT
  have hn : 1≤n := by omega
  let E := clippedBound D B G
  apply time_of_product D B G (N:=Real.exp (c*perRowRate n)) hT
    (fun j hj => H hn hj.le E D G hcap)
  have he : (E:ℝ) ≤ K^2*(n:ℝ) := (Nat.cast_le.mpr (clippedBound_le_maxDiag D B G)).trans
    (maxDiag_le_real G (by positivity) hcap)
  have hnn : (1:ℝ)≤n := by exact_mod_cast hn
  have h2 : (E:ℝ)≤K^2*(n:ℝ)^2 := he.trans (by gcongr; nlinarith)
  rw [add_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (F n E hn h2) (Real.exp_pos _).le

end HadamardCount.Listing
