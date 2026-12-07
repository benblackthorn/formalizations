/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Meter.ProgramTime
public import HadamardCount.Listing.Program.MinorBound

/-!
# The time bounds of the program

`program_perRowTime`, `program_finiteTime` and `program_traceTime` bound the time of the
program by `exp (C * rate) * programTimePoly m n (gramBits G) + 4 (boundBits B + 1)^2` on
every input under the per-row cap, for signs and ternary entries, and under the trace bound
`tr G ≤ K^2 n^2`, from the bounds for the full search and for the search on a principal
submatrix. The rate is `perRowRate n` in the first two and
`Counting.singleScaleTraceCapRate n` in the third. Neither the entry bound nor its bit
length is a factor of the time of the search; reading the entry bound adds
`4 (boundBits B + 1)^2` once.
-/

public section


namespace HadamardCount.Listing
open Instructions

private theorem programCharge {m n : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m) {σ : Type}
    (emit : ZMat m n → σ → σ) (s : σ) {R c d : ℝ} (hR : 0≤R) (hc : 0<c)
    (hdir : (bitTime n D (some (clippedBound D B G)) G:ℝ) ≤
      Real.exp (c*R)*(timePolynomial m n (gramBits G):ℝ)+4*((boundBits
        (some (clippedBound D B G)):ℝ)+1)^2)
    (hpiv : ∀ P : Plan m, (Elimination.certifiedPlan n G).plan=some P →
      nonnegative G=true →
      (bitTime n D (some (clippedBound D B G)) (G.submatrix P.row P.row):ℝ) ≤
        Real.exp (d*R)*(pivotTimePoly m n (gramBits G):ℝ)) :
    ((program n D B G emit s).time:ℝ) ≤
      Real.exp (max c d*R)*(programTimePoly m n (gramBits G):ℝ)+4*((boundBits B:ℝ)+1)^2 := by
  have hT : 1≤Real.exp (max c d*R) :=
    Real.one_le_exp (mul_nonneg (hc.le.trans (le_max_left _ _)) hR)
  have h1 : Real.exp (c*R) ≤ Real.exp (max c d*R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hR)
  have h2 : Real.exp (d*R) ≤ Real.exp (max c d*R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)
  apply program_time_trans D B G emit s _ hT
  · exact hdir.trans (add_le_add (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) le_rfl)
  · intro P hp hg
    exact (hpiv P hp hg).trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))

theorem program_perRowTime (hs : Counting.MultiscalePerRowBound) (K : ℝ) (hk : 1≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ {m n : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
      {σ : Type} (emit : ZMat m n → σ → σ) (s : σ), PerRowCap n G K →
      ((program n D B G emit s).time:ℝ) ≤
        Real.exp (C*perRowRate n)*(programTimePoly m n (gramBits G):ℝ)+
        4*((boundBits B:ℝ)+1)^2 := by
  obtain ⟨c,hc,H⟩ := perRowTime hs K hk
  obtain ⟨d,_hd,M⟩ := minor_perRowTime hs K hk
  refine ⟨max c d,hc.trans_le (le_max_left _ _),?_⟩
  intro m n D B G σ emit s hcap
  apply programCharge D B G emit s (perRowRate_nonneg n) hc
    (H D (some (clippedBound D B G)) G hcap)
  intro P hP _
  exact M D G P.row _ (Elimination.certifiedPlan_sound hP).2.1 (radius_le_maxEntry D B G) hcap

theorem program_finiteTime (hs : Counting.MultiscalePerRowBound) :
    ∃ C : ℝ, 0<C ∧ ∀ {m n : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
      {σ : Type} (emit : ZMat m n → σ → σ) (s : σ), (D = .sign ∨ D = .ternary) →
      ((program n D B G emit s).time:ℝ) ≤
        Real.exp (C*perRowRate n)*(programTimePoly m n (gramBits G):ℝ)+
        4*((boundBits B:ℝ)+1)^2 := by
  obtain ⟨c,hc,H⟩ := finiteTime hs
  obtain ⟨d,_hd,M⟩ := minor_finiteTime hs
  refine ⟨max c d,hc.trans_le (le_max_left _ _),?_⟩
  intro m n D B G σ emit s hD
  apply programCharge D B G emit s (perRowRate_nonneg n) hc
    (H D (some (clippedBound D B G)) G hD)
  intro P hP _
  exact M D G P.row _ hD (Elimination.certifiedPlan_sound hP).2.1 (radius_le_maxEntry D B G)

theorem program_traceTime (hs : Counting.MultiscalePerRowBound)
    (ht : Counting.SingleScaleTraceCapBound) (K : ℝ) (hk : 1≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ {m n : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
      {σ : Type} (emit : ZMat m n → σ → σ) (s : σ), ((Matrix.trace G:ℤ):ℝ)≤K^2*(n:ℝ)^2 →
      ((program n D B G emit s).time:ℝ) ≤
        Real.exp (C*Counting.singleScaleTraceCapRate n)*(programTimePoly m n (gramBits G):ℝ)+
        4*((boundBits B:ℝ)+1)^2 := by
  obtain ⟨c,hc,H⟩ := traceTime hs ht K hk
  obtain ⟨d,_hd,M⟩ := minor_traceTime hs ht K hk
  refine ⟨max c d,hc.trans_le (le_max_left _ _),?_⟩
  intro m n D B G σ emit s hcap
  apply programCharge D B G emit s (traceCapRate_nonneg n) hc
    (H D (some (clippedBound D B G)) G hcap)
  intro P hP hdiag
  have hz := Elimination.certifiedPlan_sound hP
  exact M D G P.row _ hz.2.1 (radius_le_maxEntry D B G) hz.2.2.1 ((nonnegative_iff G).mp hdiag)
    hcap

end HadamardCount.Listing
