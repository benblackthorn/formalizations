module

public import Order25GapPairBucket
public import Order25GapPairResidual

public section

/- Ordered row equations, not an unordered half of the Gram array.
   Real and imaginary parts are taken on the physical coordinates. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair

open scoped ComplexConjugate

/-- Take the real part of each entry of a complex velocity matrix. -/
@[expose]
def realPart (X : V) : Matrix Axis Axis ℝ := Matrix.of fun i j => (X i j).re
/-- Take the imaginary part of each entry of a complex velocity matrix. -/
@[expose]
def imagPart (X : V) : Matrix Axis Axis ℝ := Matrix.of fun i j => (X i j).im

theorem parts (z : ℂ) :
    Complex.ofRealHom z.re + Complex.I * Complex.ofRealHom z.im = z := by
  change (z.re:ℂ) + Complex.I * (z.im:ℂ) = z
  apply Complex.ext <;> simp

theorem split_row (H : Square) (X : V) (i l : Axis) :
    rowValue (RingHom.id ℂ) H X i l =
      rowValue Complex.ofRealHom H (realPart X) i l +
        Complex.I * rowValue Complex.ofRealHom H (imagPart X) i l := by
  unfold rowValue
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  let w := H i j * conj (H l j)
  change w * (X i j - X l j) =
    w * (Complex.ofRealHom (X i j).re - Complex.ofRealHom (X l j).re) +
    Complex.I * (w * (Complex.ofRealHom (X i j).im - Complex.ofRealHom (X l j).im))
  calc
    _ = w * ((Complex.ofRealHom (X i j).re + Complex.I * Complex.ofRealHom (X i j).im) -
        (Complex.ofRealHom (X l j).re + Complex.I * Complex.ofRealHom (X l j).im)) := by
      rw [parts,parts]
    _ = _ := by ring

theorem swapped_row (H : Square) (Y : Matrix Axis Axis ℝ) (i l : Axis) :
    conj (rowValue Complex.ofRealHom H Y l i) =
      -rowValue Complex.ofRealHom H Y i l := by
  have hr (x : ℝ) : conj (Complex.ofRealHom x) = Complex.ofRealHom x := by
    change conj (x:ℂ) = (x:ℂ)
    simp
  unfold rowValue
  rw [map_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have cc : conj (conj (H i j)) = H i j := by simp
  rw [map_mul,map_mul,map_sub,hr,hr,cc]
  ring

private theorem two_rows (H : Square) (X : V)
    (ok : ∀ i l, rowValue (RingHom.id ℂ) H X i l = 0) (i l : Axis) :
    rowValue Complex.ofRealHom H (realPart X) i l = 0 ∧
    rowValue Complex.ofRealHom H (imagPart X) i l = 0 := by
  let r := rowValue Complex.ofRealHom H (realPart X) i l
  let t := rowValue Complex.ofRealHom H (imagPart X) i l
  have pos : r + Complex.I * t = 0 := (split_row H X i l).symm.trans (ok i l)
  have neg := congrArg (fun z : ℂ => conj z) ((split_row H X l i).symm.trans (ok l i))
  have ci : conj Complex.I = -Complex.I := by simp
  change conj (rowValue Complex.ofRealHom H (realPart X) l i +
    Complex.I * rowValue Complex.ofRealHom H (imagPart X) l i) = conj 0 at neg
  rw [map_add,map_mul,ci,swapped_row,swapped_row,map_zero] at neg
  change -r + -Complex.I * -t = 0 at neg
  have re : r = 0 := by
    apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
    calc
      _ = (r + Complex.I*t) - (-r + -Complex.I * -t) := by ring
      _ = 2 * 0 := by rw [pos,neg]; ring
  have ni : Complex.I ≠ 0 := by
    intro h
    have bad := congrArg Complex.im h
    simp at bad
  rw [re,zero_add] at pos
  exact ⟨re,(mul_eq_zero.mp pos).resolve_left ni⟩

theorem split_equations (H : Square) (X : V) :
    X ∈ eqs (RingHom.id ℂ) H ↔
      realPart X ∈ eqs Complex.ofRealHom H ∧ imagPart X ∈ eqs Complex.ofRealHom H := by
  rw [rows_iff,rows_iff,rows_iff]
  constructor
  · intro h
    exact ⟨fun i l => (two_rows H X h i l).1,fun i l => (two_rows H X h i l).2⟩
  · rintro ⟨r,t⟩ i l
    rw [split_row,r i l,t i l,mul_zero,add_zero]

theorem real_modes (b : Bool) (X : V) :
    packed b 1 (pack X) = pack X ↔
      realPart X ∈ eqs Complex.ofRealHom (board b 1) ∧
      imagPart X ∈ eqs Complex.ofRealHom (board b 1) := by
  have e : extend (RingHom.id ℂ) X = X := by
    apply Matrix.ext
    intro i j
    rfl
  have h := eqs_iff_modes b 1 (by decide) (RingHom.id ℂ) X
  rw [e] at h
  exact h.symm.trans (split_equations _ X)

end LegendrePairs.Order25.FifthCensus.GapPair
end
