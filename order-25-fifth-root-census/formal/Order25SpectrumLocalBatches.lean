module

public import Order25SpectrumCover
import Order25GapPairRational

public section

/- Take pair differences in every ordered cell. All four reduced batches use the same fifth
character. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.LocalPacket

open LegendrePairs.Order25.Lines (tone tone_sub)
open scoped ComplexConjugate

variable {K : Type} [Field K]

/-- Evaluate the exponent table after multiplying its entries by u modulo five. -/
@[expose]
def play (B : EMatrix) (u : F) : Square := fun i j => tone (u*B i j)

theorem at_one (B : EMatrix) : play B 1 = entries phase B := by
  funext i j
  change tone (1*B i j) = tone (B i j)
  rw [one_mul]

/-- Sum velocity differences over the columns where the ordered exponent difference is t. -/
@[expose]
def batch (b : EMatrix) (X : Matrix Axis Axis K) (i l : Axis) (t : F) : K :=
  ∑ j, if b i j - b l j = t then X i j - X l j else 0

/-- For every ordered row pair the five sums indexed by exponent difference agree. -/
@[expose]
def equalBatches (b : EMatrix) (X : Matrix Axis Axis K) : Prop :=
  ∀ i l, four (batch b X i l) = (0,0,0,0)

theorem batch_read (σ : K →+* ℂ) (b : EMatrix) (u : F)
    (X : Matrix Axis Axis K) (i l : Axis) :
    rowValue σ (play b u) X i l = sumAt σ (batch b X i l) u := by
  unfold rowValue sumAt batch
  simp only [map_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (b i j-b l j)]
  · rw [ite_eq_left rfl,map_sub]
    change tone (u*b i j) * conj (tone (u*b l j)) *
      (σ (X i j)-σ (X l j)) = _
    rw [mul_sub u (b i j) (b l j),tone_sub]
  · intro t _ ne
    rw [ite_eq_right (Ne.symm ne),map_zero,mul_zero]
  · simp

theorem shared (b : EMatrix) (X : V) :
    equalBatches b X ↔ ∀ u : F, u≠0 → X ∈ eqs (RingHom.id ℂ) (play b u) := by
  constructor
  · intro e u hu
    rw [rows_iff]
    intro i l
    rw [batch_read]
    exact (all_freq_iff (RingHom.id ℂ) _).mpr (e i l) u hu
  · intro h i l
    apply (all_freq_iff (RingHom.id ℂ) _).mp
    intro u hu
    rw [← batch_read]
    exact (rows_iff _ _ _).mp (h u hu) i l

theorem rational_input (b : EMatrix) (X : Matrix Axis Axis ℚ) :
    X ∈ eqs (Rat.castHom ℂ) (entries phase b) ↔ equalBatches b X := by
  rw [← at_one,rows_iff]
  simp only [equalBatches,batch_read,fun x => four_read (Rat.castHom ℂ) x 1 (by decide),
    rational_four 1 (by decide)]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.LocalPacket
end
