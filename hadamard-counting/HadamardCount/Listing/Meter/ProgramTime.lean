/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.FunctionalProgram
public import HadamardCount.Listing.Program.MinorBound

/-!
# The time and space polynomials of the program

`programTimePoly` and `programSpacePoly` bound the charges of the setup, of Bareiss
elimination, of the copy of the pivot Gram matrix with the second setup (`innerTime`,
`innerSpace`), and of the search with its leaf checks (`loopTime`, `loopSpace`);
`programTimePoly_poly` and `programSpacePoly_poly` show that they are polynomials.
`program_space` bounds the space of the program by
`programSpacePoly m n (gramBits G) + boundBits B` on every input.
`program_time_trans` bounds its metered time by
`T * programTimePoly m n (gramBits G) + 4 (boundBits B + 1)^2`.
The theorem assumes `T ≥ 1` and uses the clipped entry bound `E` in both search charges.
It requires the direct search on `G` to cost at most
`T * timePolynomial m n (gramBits G) + 4 (boundBits (some E) + 1)^2`.
If `Elimination.certifiedPlan n G` returns a plan and the diagonal is nonnegative,
the theorem requires the search on that pivot Gram matrix to cost at most
`T * pivotTimePoly m n (gramBits G)`.
-/

public section

namespace HadamardCount.Listing
open Instructions

/-- Polynomial bit-time bound for copying the pivot Gram matrix and running the inner setup. -/
@[expose] def innerTime (m n b : ℕ) :=
  pivotCopyTime m (wordBits m n b) + (Setup.timePoly (m+n) n b + 4*(b+1)^2)
/-- Polynomial bit-space bound for copying the pivot Gram matrix and running the inner setup. -/
@[expose] def innerSpace (m n b : ℕ) :=
  pivotCopySpace m (wordBits m n b) + (Setup.spacePoly (m+n) n b+b)

/-- Polynomial bit-time factor bounding the search and leaf-checking phase of `program`. -/
@[expose] def loopTime (m n b : ℕ) :=
  (timePolynomial m n b+4*(b+1)^2) +
  (1+Leaf.leafTimePoly m n b (Elimination.coeffBits m n b))*pivotTimePoly m n b

/-- Polynomial bit-space bound for the search and leaf-checking phase of `program`. -/
@[expose] def loopSpace (m n b : ℕ) :=
  (b+spacePolynomial m n b) + (pivotSpacePoly m n b+
    Leaf.leafSpacePoly m n b (Elimination.coeffBits m n b))

/-- Total polynomial bit-time factor for `program` in `(m, n, b)`. -/
@[expose] def programTimePoly (m n b : ℕ) :=
  Setup.timePoly m n b+Elimination.timePoly m n b+innerTime m n b+Search.workFactor n*loopTime m n b

/-- Total polynomial bit-space bound for `program` in `(m, n, b)`. -/
@[expose] def programSpacePoly (m n b : ℕ) :=
  Setup.spacePoly m n b + Elimination.spacePoly m n b + innerSpace m n b +
    Search.spaceFactor n * loopSpace m n b

private theorem elimTimePoly : Polynomial3 Elimination.timePoly := by
  unfold Elimination.timePoly Elimination.wordCharge Elimination.wordBits
    Elimination.quota Elimination.coeffBits Elimination.setup
  exact polynomial3_of_inst
private theorem elimSpacePoly : Polynomial3 Elimination.spacePoly := by
  unfold Elimination.spacePoly Elimination.arenaWords Elimination.wordBits
    Elimination.quota Elimination.coeffBits Elimination.setup
  exact polynomial3_of_inst
private theorem coeffPoly : Polynomial3 Elimination.coeffBits := by
  unfold Elimination.coeffBits
  exact polynomial3_of_inst
private theorem surchargePoly : Polynomial3 (fun _ _ b => 4*(b+1)^2) :=
  polynomial3_of_inst
private theorem setupFactorPoly : Polynomial3 (fun _ n _ => Search.workFactor n) := by
  unfold Search.workFactor RowScan.scanFactor
  exact polynomial3_of_inst
private theorem leafFactorPoly : Polynomial3 (fun _ n _ => Search.spaceFactor n) := by
  unfold Search.spaceFactor
  exact polynomial3_of_inst

theorem programTimePoly_poly : Polynomial3 programTimePoly := by
  have hc : Polynomial3 (fun m n b => pivotCopyTime m (wordBits m n b)) := by
    unfold pivotCopyTime wordBits coreWidth
    exact polynomial3_of_inst
  have hi := hc.add ((Setup.timePolynomial.subst
    (Polynomial3.first.add .second) .second .third).add surchargePoly)
  have hloop := (timePolynomial_poly.add surchargePoly).add
    (((Polynomial3.const 1).add (Leaf.leafTimePoly_poly coeffPoly)).mul pivotTimePoly_poly)
  exact (((Setup.timePolynomial.add elimTimePoly).add hi).add (setupFactorPoly.mul hloop))

theorem programSpacePoly_poly : Polynomial3 programSpacePoly := by
  have hc : Polynomial3 (fun m n b => pivotCopySpace m (wordBits m n b)) := by
    unfold pivotCopySpace wordBits coreWidth
    exact polynomial3_of_inst
  have hi := hc.add ((Setup.spacePolynomial.subst
    (Polynomial3.first.add .second) .second .third).add .third)
  have hloop := (Polynomial3.third.add spacePolynomial_poly).add
    (pivotSpacePoly_poly.add (Leaf.leafSpacePoly_poly coeffPoly))
  exact (((Setup.spacePolynomial.add elimSpacePoly).add hi).add (leafFactorPoly.mul hloop))

private theorem prepareInnerTime {r m n E b : ℕ} (D : Alphabet) (J : ZMat r r)
    (hr : r ≤ m+n) (hb : gramBits J ≤ b) (hE : boundBits (some E) ≤ b) :
    (Setup.prepare n D (some E) J).spent ≤ Setup.timePoly (m+n) n b + 4*(b+1)^2 := by
  apply (Setup.spent_le ..).trans
  exact Nat.add_le_add (Setup.timePolynomial.mono hr le_rfl hb)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hE 1) 2))

private theorem prepareInnerSpace {r m n E b : ℕ} (D : Alphabet) (J : ZMat r r)
    (hr : r ≤ m+n) (hb : gramBits J ≤ b) (hE : boundBits (some E) ≤ b) :
    (Setup.prepare n D (some E) J).space ≤ Setup.spacePoly (m+n) n b+b :=
  (Setup.space_le ..).trans (Nat.add_le_add (Setup.spacePolynomial.mono hr le_rfl hb) hE)

private theorem spliceTime {u z w up zp i c f y k bb : ℕ} {T : ℝ} (hT : 1 ≤ T)
    (hu : u ≤ up+4*(bb+1)^2) (hz : z ≤ zp) (hw : w ≤ i+f*y) (hi : i ≤ c)
    (hy : (y:ℝ) ≤ T*(k:ℝ)) :
    ((u+z+w:ℕ):ℝ)  ≤  T*((up+zp+c+f*k:ℕ):ℝ)+4*((bb:ℝ)+1)^2 := by
  have hnat : u+z+w ≤ up+4*(bb+1)^2+zp+(c+f*y) := Nat.add_le_add (Nat.add_le_add hu hz)
    (hw.trans (Nat.add_le_add_right hi _))
  have hv : ((u+z+w:ℕ):ℝ)  ≤  ((up+4*(bb+1)^2+zp+(c+f*y):ℕ):ℝ) := Nat.cast_le.mpr hnat
  have ho : ((up+zp+c:ℕ):ℝ)  ≤  T*((up+zp+c:ℕ):ℝ) :=
    le_mul_of_one_le_left (by positivity) hT
  push_cast at hv ho ⊢
  nlinarith [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) f)]

theorem program_time_trans {m n : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) (T : ℝ) (hT : 1 ≤ T)
    (hdirect : (bitTime n D (some (clippedBound D B G)) G:ℝ)  ≤
      T*(timePolynomial m n (gramBits G):ℝ)+
      4*((boundBits (some (clippedBound D B G)):ℝ)+1)^2)
    (hpivot : ∀ P : Plan m, (Elimination.certifiedPlan n G).plan=some P →
      nonnegative G=true →
      (bitTime n D (some (clippedBound D B G)) (G.submatrix P.row P.row):ℝ)  ≤
        T*(pivotTimePoly m n (gramBits G):ℝ)) :
    ((program n D B G emit s).time:ℝ)  ≤
      T*(programTimePoly m n (gramBits G):ℝ)+4*((boundBits B:ℝ)+1)^2 := by
  let b := gramBits G
  let E := clippedBound D B G
  let K := loopTime m n b
  let z := Elimination.certifiedPlan n G
  have hb : boundBits (some E) ≤ b := minor_boundBits G (radius_le_maxEntry D B G)
  have hD : (bitTime n D (some E) G:ℝ)  ≤  T*(K:ℝ) := by
    have hsmall : (boundBits (some E):ℝ) ≤ (b:ℝ) := Nat.cast_le.mpr hb
    have hw : 4*((boundBits (some E):ℝ)+1)^2  ≤  T*(4*((b:ℝ)+1)^2) := by
      apply le_trans _ (le_mul_of_one_le_left (by positivity) hT); gcongr
    have hk : timePolynomial m n b+4*(b+1)^2 ≤ K := Nat.le_add_right _ _
    calc _  ≤  T*(timePolynomial m n b:ℝ)+4*((boundBits (some E):ℝ)+1)^2 := hdirect
         _  ≤  T*((timePolynomial m n b+4*(b+1)^2:ℕ):ℝ) := by push_cast; nlinarith
         _  ≤  _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (zero_le_one.trans hT)
  have hin := Setup.spent_le n D B G
  have hz := Elimination.certifiedPlan_time n G
  rw [program_eq]
  by_cases hd : nonnegative G=true
  · rw [ite_eq_left hd]
    cases hP : (Elimination.certifiedPlan n G).plan with
    | none =>
      exact spliceTime hT hin hz (fullSearch_time n D (some E) G emit s)
        ((prepareInnerTime (m:=m) (n:=n) (b:=b) (E:=E) D G (by omega) le_rfl hb).trans
          (Nat.le_add_left _ _)) hD
    | some P =>
      let J := G.submatrix P.row P.row
      let bc := Elimination.coeffBits m n b
      have hc := Elimination.certifiedPlan_sound hP
      have hr := hc.2.1
      have hrows : P.r ≤ m := by simpa using Fintype.card_le_of_injective P.row hc.2.2.1
      have hcharge := Output.pivotCharge_le P D E bc G hr
      have hp := hpivot P hP hd
      have hk : (1+Leaf.leafTimePoly m n b bc)*pivotTimePoly m n b  ≤  K := Nat.le_add_left _ _
      have hY : (Output.pivotCharge (n:=n) P D E bc G:ℝ) ≤ T*(K:ℝ) := by
        calc _  ≤  (((1+Leaf.leafTimePoly m n b bc)*bitTime n D (some E) J:ℕ):ℝ) :=
              Nat.cast_le.mpr hcharge
             _  ≤  T*(((1+Leaf.leafTimePoly m n b bc)*pivotTimePoly m n b:ℕ):ℝ) := by
                 push_cast; have hh :=
                   mul_le_mul_of_nonneg_left hp (by positivity :
                     0 ≤ (1+Leaf.leafTimePoly m n b bc:ℝ))
                 dsimp [J,E,b] at *; nlinarith
             _  ≤  _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (zero_le_one.trans hT)
      have hcopy : pivotCopyTime P.r (wordBits m n b) ≤ pivotCopyTime m (wordBits m n b) := by
        unfold pivotCopyTime
        gcongr
      exact spliceTime hT hin hz (pivotSearch_time P D E b bc G emit s)
        (Nat.add_le_add hcopy
          (prepareInnerTime (m:=m) (n:=n) (b:=b) (E:=E) D J (by omega)
            (minor_gramBits G P.row) hb)) hY
  · rw [ite_eq_right hd]
    have hlow : Setup.timePoly m n b ≤ programTimePoly m n b := by
      unfold programTimePoly; omega
    have hi : ((Setup.prepare n D B G).spent:ℝ)  ≤
      ((Setup.timePoly m n b+4*(boundBits B+1)^2:ℕ):ℝ) :=
      Nat.cast_le.mpr hin
    have hlow' := (Nat.cast_le.mpr hlow : (Setup.timePoly m n b:ℝ) ≤
      (programTimePoly m n b:ℝ))
    have hbig := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (programTimePoly m n b)) hT
    push_cast at hi; exact hi.trans (add_le_add (hlow'.trans hbig) le_rfl)

theorem program_space {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    (program n D B G emit s).space  ≤  programSpacePoly m n (gramBits G)+boundBits B := by
  let b := gramBits G
  let E := clippedBound D B G
  let K := loopSpace m n b
  have hE := radius_le_maxEntry D B G
  have hb : boundBits (some E) ≤ b := minor_boundBits G hE
  have hu := Setup.space_le n D B G
  have hz := Elimination.certifiedPlan_space n G
  have splice {w j y : ℕ} (hw : w ≤ j+Search.spaceFactor n*y)
      (hj : j ≤ innerSpace m n b) (hy : y ≤ K) :
      (Setup.prepare n D B G).space+(Elimination.certifiedPlan n G).storage+w  ≤
        programSpacePoly m n b+boundBits B := by
    have hh := Nat.add_le_add hj (Nat.mul_le_mul_left (Search.spaceFactor n) hy)
    unfold programSpacePoly; dsimp only [b,K] at *; omega
  rw [program_eq]
  by_cases hd : nonnegative G = true
  · rw [ite_eq_left hd]
    cases hP : (Elimination.certifiedPlan n G).plan with
    | none =>
      have hy : storageBits n D (some E) G ≤ K := (polynomial_space n D (some E) G).trans
        ((Nat.add_le_add_right hb _).trans (Nat.le_add_right _ _))
      exact splice (fullSearch_space n D (some E) G emit s)
        ((prepareInnerSpace (m:=m) (n:=n) (b:=b) (E:=E) D G (by omega) le_rfl hb).trans
          (Nat.le_add_left _ _)) hy
    | some P =>
      let J := G.submatrix P.row P.row
      let bc := Elimination.coeffBits m n b
      have hc := Elimination.certifiedPlan_sound hP
      have hr := hc.2.1
      have hrows : P.r ≤ m := by simpa using Fintype.card_le_of_injective P.row hc.2.2.1
      have hminor := minor_space D G P.row E hr hE
      have hsp := Output.spacePivot_le P D E bc G hr
      have hy : Output.spacePivot (n:=n) P D E bc G  ≤  K :=
        hsp.trans ((Nat.add_le_add_right hminor _).trans (Nat.le_add_left _ _))
      have hcopy : pivotCopySpace P.r (wordBits m n b) ≤ pivotCopySpace m (wordBits m n b) := by
        unfold pivotCopySpace
        gcongr
      exact splice (pivotSearch_space P D E b bc G emit s)
        (Nat.add_le_add hcopy
          (prepareInnerSpace (m:=m) (n:=n) (b:=b) (E:=E) D J (by omega)
            (minor_gramBits G P.row) hb)) hy
  · rw [ite_eq_right hd]
    change (Setup.prepare n D B G).space ≤ programSpacePoly m n (gramBits G)+boundBits B
    unfold programSpacePoly
    omega

end HadamardCount.Listing
