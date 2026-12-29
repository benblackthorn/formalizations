module

public import Order25GapPairData
import Order25LinesEntries

public section

/- Exact exponent buckets on the input rows. Four coordinates mean
   subtract bucket 4, not throw away bucket 4. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair

open scoped ComplexConjugate
open LegendrePairs.Order25.Lines (tone tone_sub tone_zero orth)

/-- Four coefficients for powers zero through three after eliminating the fourth power. -/
abbrev Ticket (K : Type) := K × K × K × K

variable {K : Type} [Field K]

/-- Sum velocity differences over columns with a prescribed exponent difference t. -/
@[expose]
def bucket (b : Bool) (X : Matrix Axis Axis K) (i l : Axis) (t : F) : K :=
  ∑ j, if digit b i j - digit b l j = t then X i j - X l j else 0

/-- Eliminate the fourth power of the root by subtracting its coefficient from the other four. -/
@[expose]
def four (x : F → K) : Ticket K :=
  (x 0-x 4,x 1-x 4,x 2-x 4,x 3-x 4)

/-- Evaluate the four coefficients at the root with exponent u after mapping the scalars to ℂ. -/
@[expose]
def evaluate (σ : K →+* ℂ) (u : F) (v : Ticket K) : ℂ :=
  σ v.1 + tone u * σ v.2.1 + tone (u*2) * σ v.2.2.1 + tone (u*3) * σ v.2.2.2

/-- The additive Fourier sum of the five residue totals at frequency u. -/
@[expose]
def sumAt (σ : K →+* ℂ) (x : F → K) (u : F) : ℂ :=
  ∑ t, tone (u*t) * σ (x t)

/-- The ordered first-order row equation evaluated on a velocity matrix over K. -/
@[expose]
def rowValue (σ : K →+* ℂ) (H : Square) (X : Matrix Axis Axis K) (i l : Axis) : ℂ :=
  ∑ j, H i j * conj (H l j) * (σ (X i j) - σ (X l j))

theorem rows_iff (σ : K →+* ℂ) (H : Square) (X : Matrix Axis Axis K) :
    X ∈ eqs σ H ↔ ∀ i l, rowValue σ H X i l = 0 := by
  constructor
  · intro h i l
    by_cases e : i=l
    · subst l
      simp [rowValue]
    · exact h i l e
  · exact fun h i l _ => h i l

theorem bucket_read (σ : K →+* ℂ) (b : Bool) (u : F)
    (X : Matrix Axis Axis K) (i l : Axis) :
    rowValue σ (board b u) X i l = sumAt σ (bucket b X i l) u := by
  unfold rowValue sumAt bucket
  simp only [map_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (digit b i j-digit b l j)]
  · rw [ite_eq_left rfl,map_sub]
    change tone (u*digit b i j) * conj (tone (u*digit b l j)) *
      (σ (X i j)-σ (X l j)) = _
    rw [mul_sub u (digit b i j) (digit b l j),tone_sub]
  · intro t _ ne
    rw [ite_eq_right (Ne.symm ne),map_zero,mul_zero]
  · simp

theorem five_sum (f : F → ℂ) :
    (∑ t, f t) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have allFive : (Finset.univ : Finset F) = {0,1,2,3,4} := by decide
  rw [allFive,Finset.sum_insert (by decide : (0:F) ∉ ({1,2,3,4} : Finset F)),
    Finset.sum_insert (by decide : (1:F) ∉ ({2,3,4} : Finset F)),
    Finset.sum_insert (by decide : (2:F) ∉ ({3,4} : Finset F)),
    Finset.sum_insert (by decide : (3:F) ∉ ({4} : Finset F)),Finset.sum_singleton]
  ring

theorem four_read (σ : K →+* ℂ) (x : F → K) (u : F) (hu : u ≠ 0) :
    sumAt σ x u = evaluate σ u (four x) := by
  have off : (∑ t, tone (u*t) * σ (x 4)) = 0 := by
    rw [← Finset.sum_mul,orth _ hu,zero_mul]
  calc
    _ = ∑ t, tone (u*t) * σ (x t - x 4) := by
      simp only [map_sub,mul_sub,Finset.sum_sub_distrib,off,sub_zero,sumAt]
    _ = _ := by
      rw [five_sum]
      simp only [evaluate,four,mul_zero,mul_one,tone_zero,one_mul,sub_self,map_zero,add_zero]

theorem four_zero (x : F → K) :
    four x = (0,0,0,0) ↔ ∀ t : F, x t = x 4 := by
  constructor
  · intro h t
    have v : x 0 = x 4 ∧ x 1 = x 4 ∧ x 2 = x 4 ∧ x 3 = x 4 := by
      simpa [four,sub_eq_zero] using h
    rcases (show ∀ a : F, a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 by decide) t with
      e|e|e|e|e
    · rw [e]; exact v.1
    · rw [e]; exact v.2.1
    · rw [e]; exact v.2.2.1
    · rw [e]; exact v.2.2.2
    · exact congrArg x e
  · intro h
    unfold four
    rw [h 0,h 1,h 2,h 3,sub_self]

theorem ticket_iff (σ : K →+* ℂ) (b : Bool) (u : F) (hu : u ≠ 0)
    (X : Matrix Axis Axis K) :
    X ∈ eqs σ (board b u) ↔ ∀ i l, evaluate σ u (four (bucket b X i l)) = 0 := by
  rw [rows_iff]
  simp only [bucket_read,fun x => four_read σ x u hu]

end LegendrePairs.Order25.FifthCensus.GapPair
end
