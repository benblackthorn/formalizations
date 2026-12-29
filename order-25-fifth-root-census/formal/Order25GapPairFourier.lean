module

public import Order25GapPairData
import Order25LinesEntries

public section

/- The basis is the same for both boards and all clocks. The first
   packed argument is (s,k); the second is (p,r), never (r,p). -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair

open LegendrePairs.Order25.Lines (tone tone_add tone_zero orth axis_card)

/-- A complex velocity matrix indexed by the two copies of the plane. -/
abbrev V := Matrix Axis Axis ℂ
/-- A complex value for each outer block and each inner frequency pair. -/
abbrev Modes := LegendrePairs.Order25.FifthCensus.Square

/-- The dot product of a frequency and an inner position over the field of five elements. -/
@[expose]
def dot (p z : Axis) : F := p.1*z.1+p.2*z.2

/-- Synthesize the inner function by a sum of characters with positive exponent. -/
@[expose]
def wave (x : Axis → ℂ) (z : Axis) : ℂ := ∑ p, tone (dot p z) * x p

/-- Extract the coefficient of p with the negative character and the factor 1/25. -/
@[expose]
def analyse (X : Axis → ℂ) (p : Axis) : ℂ :=
  (∑ z, tone (-(dot p z)) * X z) * (25:ℂ)⁻¹

theorem dot_sum (p q : Axis) :
    (∑ z : Axis, tone (dot p z - dot q z)) = if p=q then (25:ℂ) else 0 := by
  by_cases e : p=q
  · subst q
    have card : Fintype.card Axis = 25 := axis_card
    simp [tone_zero,card]
  rw [ite_eq_right e]
  calc
    _ = (∑ z : F, tone ((p.1-q.1)*z)) * (∑ y : F, tone ((p.2-q.2)*y)) := by
      rw [Fintype.sum_prod_type,Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← tone_add]
      exact congrArg tone (by simp only [dot]; ring)
    _ = 0 := by
      by_cases h : p.1=q.1
      · have n : p.2 ≠ q.2 := fun t => e (Prod.ext h t)
        rw [orth _ (sub_ne_zero.mpr n),mul_zero]
      · rw [orth _ (sub_ne_zero.mpr h),zero_mul]

private theorem readout (x : Axis → ℂ) (p : Axis) :
    (∑ q : Axis, (if q=p then (25:ℂ) else 0) * x q) * (25:ℂ)⁻¹ = x p := by
  rw [Finset.sum_eq_single p]
  · rw [ite_eq_left rfl,mul_right_comm,mul_inv_cancel₀ (by norm_num : (25:ℂ) ≠ 0),one_mul]
  · intro q _ n
    rw [ite_eq_right n,zero_mul]
  · simp

theorem analyse_wave (x : Axis → ℂ) (p : Axis) : analyse (wave x) p = x p := by
  refine Eq.trans ?_ (readout x p)
  unfold analyse wave
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply congrArg (fun a : ℂ => a * (25:ℂ)⁻¹)
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← dot_sum q p,Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← mul_assoc,← tone_add]
  exact congrArg (fun d : F => tone d * x q) (by ring)

theorem wave_analyse (X : Axis → ℂ) (z : Axis) : wave (analyse X) z = X z := by
  refine Eq.trans ?_ (readout X z)
  unfold wave analyse
  simp only [← mul_assoc,Finset.mul_sum]
  rw [← Finset.sum_mul,Finset.sum_comm]
  apply congrArg (fun a : ℂ => a * (25:ℂ)⁻¹)
  refine Finset.sum_congr rfl fun y _ => ?_
  have delta : (if y=z then (25:ℂ) else 0) =
      ∑ p : Axis, tone (dot z p - dot y p) := by
    rw [dot_sum]
    by_cases h : y=z
    · subst y; rfl
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  rw [delta,Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← tone_add]
  exact congrArg (fun d : F => tone d * X y) (by unfold dot; ring)

/-- Synthesize each block from its 25 Fourier coefficients. -/
@[expose]
def unpack (x : Modes) : V :=
  Matrix.of fun i j => wave (x (i.1,j.1)) (i.2,j.2)

/-- Take Fourier coefficients in the two inner indices of each block. -/
def pack (X : V) : Modes := fun a =>
  analyse (fun z => X (a.1,z.1) (a.2,z.2))

theorem pack_at (X : V) (a p : Axis) :
    pack X a p = analyse (fun z => X (a.1,z.1) (a.2,z.2)) p := by rfl

theorem pack_unpack (x : Modes) : pack (unpack x) = x := by
  funext a p
  exact analyse_wave (x a) p

theorem unpack_pack (X : V) : unpack (pack X) = X := by
  apply Matrix.ext
  intro i j
  exact wave_analyse (fun z : Axis => X (i.1,z.1) (j.1,z.2)) (i.2,j.2)

/-- The blockwise Fourier synthesis isomorphism from modes to velocities. -/
@[expose]
def frame : Modes ≃ₗ[ℂ] V where
  toFun := unpack
  invFun := pack
  left_inv := pack_unpack
  right_inv := unpack_pack
  map_add' x y := by
    apply Matrix.ext
    intro i j
    change wave (fun p => x (i.1,j.1) p + y (i.1,j.1) p) (i.2,j.2) =
      wave (x (i.1,j.1)) (i.2,j.2) + wave (y (i.1,j.1)) (i.2,j.2)
    simp only [wave,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    apply Matrix.ext
    intro i j
    change wave (fun p => c * x (i.1,j.1) p) (i.2,j.2) =
      c * wave (x (i.1,j.1)) (i.2,j.2)
    unfold wave
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring

end LegendrePairs.Order25.FifthCensus.GapPair
end
