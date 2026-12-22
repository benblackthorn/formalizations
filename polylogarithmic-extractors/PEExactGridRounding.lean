module

public import Mathlib.Data.Nat.Choose.Bounds
public import PEBookCore
import Mathlib.Algebra.Order.Ring.Abs

public section
noncomputable section

/-! # Counts of exceptional rows at precision H -/

section

namespace PolylogExtractors.Mosaic

/-- Reciprocal of the slack δ in the folded list estimate. -/
@[expose] def slackDen : ℕ := 10000 * 3^36

/-- Whole bits reserved from width `a` by the folded list slack. -/
@[expose] def lostBits (a : ℕ) := a/slackDen

/-- Pivot threshold one above the integer quotient of `H` by `a`. -/
@[expose] def pivotCount (a H : ℕ) := H / a + 1

/-- Failure threshold covering `100 * H` bits when `lostBits a` is positive. -/
@[expose] def failCount (a H : ℕ) := 100*H/lostBits a + 1

/-- Maximum number of prescribed empty rows budgeted at precision `H`. -/
@[expose] def emptyCount (H : ℕ) := 100000*H

variable {a H : ℕ}

theorem den_pos : 1 ≤ slackDen := by unfold slackDen; decide

theorem lost_pos (ha : slackDen ≤ a) : 1 ≤ lostBits a :=
  (Nat.le_div_iff_mul_le den_pos).mpr ((one_mul slackDen).trans_le ha)

theorem lost_size (ha : slackDen ≤ a) : a ≤ 2*slackDen * lostBits a := by
  have left := Nat.div_add_mod a slackDen
  have right := Nat.mod_lt a den_pos
  have lo := Nat.le_mul_of_pos_right slackDen (lost_pos ha)
  rw [mul_assoc]
  unfold lostBits at *
  omega

theorem pivot_counts (ha : 1 ≤ a) (hH : a ≤ H) :
    H ≤ a*pivotCount a H ∧ (a+1)*pivotCount a H ≤ 4*H := by
  have lo := Nat.div_add_mod H a
  have rem := Nat.mod_lt H ha
  have cap := Nat.mul_div_le H a
  have l : a * pivotCount a H ≤ 2*H := by
    rw [pivotCount,mul_add,mul_one]
    omega
  have u := Nat.le_mul_of_pos_left (pivotCount a H) ha
  rw [add_mul,one_mul]
  constructor
  · rw [pivotCount,mul_add,mul_one]; omega
  omega

theorem fail_counts (ha : slackDen ≤ a) (hH : a ≤ H) :
    100*H ≤ lostBits a*failCount a H ∧
    a*failCount a H ≤ (200*slackDen+1)*H ∧ failCount a H ≤ emptyCount H := by
  have pos := lost_pos ha
  have rem := Nat.mod_lt (100*H) pos
  have lo := Nat.div_add_mod (100*H) (lostBits a)
  have cap := Nat.mul_div_le (100*H) (lostBits a)
  have inc := Nat.mul_le_mul_right (100*H/lostBits a) (lost_size ha)
  rw [mul_assoc] at inc
  have eq := inc.trans (Nat.mul_le_mul_left (2*slackDen) cap)
  have h := Nat.div_le_self (100*H) (lostBits a)
  have hh := (den_pos.trans ha).trans hH
  unfold failCount emptyCount
  rw [mul_add, mul_one, mul_add a, mul_one]
  unfold slackDen at eq ⊢
  omega

end PolylogExtractors.Mosaic

end

/-! ## A single reserve for folded labels and path tests -/

section

namespace PolylogExtractors.Mosaic

/-- Size and width conditions ensuring the reserved bits cover `n^20` possibilities. -/
structure IndexRange (n a : ℕ) : Prop where
  large : 100000 ≤ n
  scale : 2*slackDen ≤ a
  small : a ≤ n
  reserve : n^20 ≤ 2^lostBits a

variable {n a : ℕ}

theorem IndexRange.width (h : IndexRange n a) : 80 ≤ a := by
  have := h.scale
  unfold slackDen at this
  omega

theorem IndexRange.lost (h : IndexRange n a) : 2 ≤ lostBits a ∧ 3*lostBits a ≤ a := by
  refine ⟨(Nat.le_div_iff_mul_le den_pos).mpr h.scale,?_⟩
  rw [lostBits, mul_comm]
  exact (Nat.mul_le_mul_left _ (by unfold slackDen; decide : 3 ≤ slackDen)).trans
    (Nat.div_mul_le_self _ _)

theorem IndexRange.reserve_le (h : IndexRange n a) {b : ℕ} (hb : b ≤ 20) : n^b ≤ 2^a :=
  (Nat.pow_le_pow_right (by have := h.large; omega) hb).trans (h.reserve.trans
    (Nat.pow_le_pow_right (by decide) (by have := h.lost; omega)))

theorem IndexRange.normalizer (h : IndexRange n a) {s : ℕ} (hs : s ≤ n) : 3200*s ≤ 2^a := by
  refine le_trans ?_ (h.reserve_le (by decide : 2 ≤ 20))
  rw [sq]
  exact Nat.mul_le_mul (by have := h.large; omega) hs

/-- Exceptional index allowance after reserving `lostBits a` bits twice. -/
@[expose] def exceptions (a : ℕ) := 2^(a-2*lostBits a)

theorem IndexRange.identity (h : IndexRange n a) :
    exceptions a * 2^lostBits a * 2^lostBits a = 2^a := by
  have := h.lost
  rw [exceptions,← pow_add,← pow_add]
  congr 1
  omega

/-- Costs involving the exceptional count retain an extra factor
of 2^lostBits after absorbing the polynomial overhead. -/
theorem IndexRange.charge (h : IndexRange n a) {x y : ℕ} {p : ℝ}
    (hx : x*y ≤ n^20) (hy : (2:ℝ)^a*p ≤ y) :
    ((x * exceptions a:ℕ):ℝ)*p ≤ 1/2^lostBits a := by
  have cap := Nat.mul_le_mul_right (exceptions a * 2^lostBits a) (hx.trans h.reserve)
  rw [mul_comm (2^lostBits a),h.identity] at cap
  have real : (x:ℝ)*y*(exceptions a * 2^lostBits a) ≤ (2:ℝ)^a := by exact_mod_cast cap
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^a)
  rw [mul_one, Nat.cast_mul]
  calc
    _ = x * ((2:ℝ)^a*p) * (exceptions a * 2^lostBits a) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg x)) (by positivity)).trans real

end PolylogExtractors.Mosaic

end

/-! ## One denominator for both batch sizes -/

section

namespace PolylogExtractors.Mosaic.Joint

/-- Multiplier converting the sparse row threshold `m` into the batch size. -/
@[expose] def ratio := 256 * slackDen
/-- Batch size chosen to tolerate up to `3 * m` deletions. -/
@[expose] def batch (m : ℕ) := ratio*m
/-- Large batch threshold for the number of sparse rows, linear in precision. -/
@[expose] def bigKeep (h : ℕ) := 1048576*h
/-- Small batch threshold for sparse rows, proportional to the pivot count. -/
@[expose] def smallKeep (a h : ℕ) := 1024*pivotCount a h
/-- Bits per excess row covering the batch's record and index costs. -/
@[expose] def atomBits (a L : ℕ) := 2*ratio*(L+4*a+2)
/-- Width multiplier ensuring the reserved bits cover the batch description. -/
@[expose] def batchScale := 1024*ratio*slackDen

variable {n a s T h m L : ℕ}

/-- Width and precision conditions for both batches on `T` words of length `s`. -/
structure Margins (n a s T h : ℕ) : Prop where
  index : IndexRange n a
  width : batchScale*scale n ≤ a
  low : a ≤ s
  high : s ≤ n
  labels : T ≤ n
  base : a ≤ h
  sum : T*s+3 ≤ h
  cap : h ≤ n^3

theorem batch_pos (hm : 0 < m) : 0 < batch m :=
  Nat.mul_pos (by unfold ratio slackDen; decide) hm

theorem batch_reserve (m : ℕ) : 6*m ≤ batch m :=
  Nat.mul_le_mul_right _ (by unfold ratio slackDen; decide)

theorem Margins.room (g : Margins n a s T h) (hm : 0 < m) :
    2 + (10*scale n)*batch m ≤ lostBits a*m := by
  have r : 2 + (10*scale n)*ratio ≤ lostBits a := by
    apply (Nat.le_div_iff_mul_le den_pos).mpr
    refine le_trans ?_ g.width
    unfold batchScale ratio slackDen
    have z : 1 ≤ scale n := by unfold scale; omega
    omega
  refine le_trans ?_ (Nat.mul_le_mul_right m r)
  rw [add_mul,mul_assoc (10*scale n) ratio m,batch]
  omega

theorem Margins.big (g : Margins n a s T h) :
    batch (bigKeep h) ≤ n^8 := by
  have n0 := g.index.large
  have r : ratio ≤ n := by
    refine le_trans ?_ (g.width.trans g.index.small)
    have sn : 1 ≤ scale n := by unfold scale; omega
    exact (by unfold batchScale ratio slackDen; decide : ratio ≤ batchScale).trans
      (Nat.le_mul_of_pos_right _ sn)
  have w : 1048576 ≤ n^2 :=
    (by decide : 1048576 ≤ (100000:ℕ)^2).trans (Nat.pow_le_pow_left n0 2)
  refine le_trans (Nat.mul_le_mul r (Nat.mul_le_mul w g.cap)) ?_
  rw [← pow_add,← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem Margins.little (g : Margins n a s T h) :
    batch (smallKeep a h) ≤ batch (bigKeep h) := by
  apply Nat.mul_le_mul_left
  have hh := g.sum
  have x := Nat.div_le_self h a
  unfold bigKeep smallKeep pivotCount
  omega

theorem atom_room (hm : 2*T ≤ m) :
    (L+4*a+2)*batch m ≤ atomBits a L * (m-T) := by
  unfold atomBits batch
  calc
    _ = ((ratio*(L+4*a+2))*m) := by ring
    _ ≤ (ratio*(L+4*a+2))*(2*(m-T)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

end PolylogExtractors.Mosaic.Joint

end

/-! ## Counting records and charging their atoms -/

section

namespace PolylogExtractors.Mosaic.Joint

variable {T N Q B a L m k : ℕ}

theorem flags_cost (hN : N ≤ 2^(2*a)) (hQ : Q+1 ≤ 2^a)
    (hT : 1+T ≤ 2^a) (hq : 1 ≤ Q) (room : (L+4*a+2)*Q ≤ B*(m-T)) :
    (N.choose Q : ℝ) * ((((Q+1)^Q * 2^(L*Q) : ℕ) : ℝ)
      * ((1+(T:ℝ))/2^(B*(m-T)))) ≤ 1/(2:ℝ)^(2*Q) := by
  have cN := (Nat.choose_le_sub_pow N Q).trans (Nat.pow_le_pow_left ((show N+1-Q ≤ N by
    omega).trans hN) Q)
  have cQ := Nat.pow_le_pow_left hQ Q
  have num : N.choose Q * ((Q+1)^Q * 2^(L*Q)) * (1+T) * 2^(2*Q) ≤ 2^(B*(m-T)) := by
    refine le_trans (Nat.mul_le_mul_right (2^(2*Q))
      (Nat.mul_le_mul (Nat.mul_le_mul cN (Nat.mul_le_mul_right _ cQ)) hT)) ?_
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    refine le_trans ?_ room
    have h := Nat.le_mul_of_pos_right a hq
    rw [add_mul,add_mul,mul_assoc 4,mul_assoc 2 a Q]
    omega
  rw [← mul_div_assoc,← mul_div_assoc,← mul_assoc,div_le_div_iff₀ (by positivity)
    (by positivity),one_mul]
  exact_mod_cast num

theorem function_cost (hT : T ≤ 2^a) (hs : a*T + 3 ≤ k) :
    6 * ((T^T:ℕ) : ℝ) ≤ (2:ℝ)^k := by
  have h : 6 * T^T ≤ 2^k := by
    refine le_trans (Nat.mul_le_mul (by decide : 6 ≤ 2^3) (Nat.pow_le_pow_left hT T)) ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast h

end PolylogExtractors.Mosaic.Joint

end

/-! ## Consequences of the margins used in the large batch -/

section

namespace PolylogExtractors.Mosaic.Joint

variable {n a s T h Q : ℕ}

theorem Margins.positive (g : Margins n a s T h) : 1 ≤ h := by
  have := g.sum
  omega

theorem Margins.enough (g : Margins n a s T h) :
    204801*h+2 ≤ batch (bigKeep h) := by
  have hh := g.positive
  refine le_trans ?_ (batch_reserve _)
  unfold bigKeep
  omega

theorem Margins.twice (g : Margins n a s T h) : 2*T ≤ bigKeep h := by
  have hs := g.index.width.trans g.low
  have le : T ≤ T*s := Nat.le_mul_of_pos_right T (by omega)
  have hh := g.sum
  unfold bigKeep
  omega

theorem Margins.names (g : Margins n a s T h) (hQ : Q ≤ n^8) : Q+1 ≤ 2^a := by
  have hn := g.index.large
  refine le_trans ?_ (g.index.reserve_le (by decide : 9 ≤ 20))
  exact (Nat.succ_le_succ hQ).trans (Nat.pow_lt_pow_right (by omega) (by decide))

theorem Margins.label_bits (g : Margins n a s T h) : 1+T ≤ 2^a := by
  rw [add_comm]
  have hl := g.index.large
  exact g.names (g.labels.trans (Nat.le_self_pow (by decide) n))

theorem Margins.functions (g : Margins n a s T h) :
    6 * ((T^T:ℕ):ℝ) ≤ (2:ℝ)^h := by
  have gt : T ≤ 2^a := (Nat.le_add_left T 1).trans g.label_bits
  refine function_cost gt ?_
  rw [mul_comm]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left T g.low) 3).trans g.sum

end PolylogExtractors.Mosaic.Joint

end

/-! ## The fine grid of admissible hit probabilities -/

section

namespace PolylogExtractors.Mosaic

/-- Largest passing numerator below `j` at denominator `W`, or zero if none passes. -/
@[expose] def latest (R W s j : ℕ) : ℕ :=
  ((Finset.range j).filter fun z => 200*s*W^R ≤ R*(W-z)^R).sup id

/-- Largest passing numerator at denominator `2^(3*a)`, or zero if none passes. -/
@[expose] def numerator (a s : ℕ) := latest (2^a) (2^(3*a)) s (2^(3*a)+1)

/-- Expected number of empty rows in an `R × R` grid of independent hits at rate `z/W` for `0 <
W` and `z ≤ W`. -/
@[expose] def expected (R W z : ℕ) : ℝ := R * (1 - (z:ℝ) / W)^R

theorem passes_iff {R W z s : ℕ} (hw : 0 < W) (hz : z ≤ W) :
    200*s*W^R ≤ R*(W-z)^R ↔ 200*(s:ℝ) ≤ expected R W z := by
  have hp : (0:ℝ) < W := by exact_mod_cast hw
  rw [expected, one_sub_div hp.ne', div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hp R),
    ← Nat.cast_sub hz]
  norm_cast

/-- One step changes the expected number of empty rows by at most
R²/W. At width d = 3*a this is at most one, even before absorbing it
in the allowance of 200*s. -/
theorem rounding_step {R W z : ℕ} (hw : R^2 ≤ W) (hz : z+1 ≤ W) :
    expected R W z ≤ expected R W (z+1) + 1 := by
  have pos : (0:ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  let x := 1 - (z:ℝ) / W
  let y := 1 - ((z+1:ℕ):ℝ) / W
  have hx : 0 ≤ x := sub_nonneg.mpr ((div_le_one pos).mpr (by exact_mod_cast (show z ≤ W by omega)))
  have hy : 0 ≤ y := sub_nonneg.mpr ((div_le_one pos).mpr (by exact_mod_cast hz))
  have small : max |x| |y| ≤ 1 := by
    rw [abs_of_nonneg hx, abs_of_nonneg hy]
    exact max_le (sub_le_self _ (by positivity)) (sub_le_self _ (by positivity))
  have gap : x-y = 1 / (W:ℝ) := by unfold x y; push_cast; ring
  have h : x^R - y^R ≤ 1 / (W:ℝ) * R := by
    refine (le_abs_self _).trans ((abs_pow_sub_pow_le x y R).trans ?_)
    rw [gap, abs_of_pos (by positivity : 0 < 1 / (W:ℝ))]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ ((abs_nonneg x).trans (le_max_left _ _)) small)
  change (R:ℝ)*x^R ≤ R*y^R + 1
  have last : (R:ℝ) * (1 / (W:ℝ) * R) ≤ 1 := by
    rw [show (R:ℝ)*(1/(W:ℝ)*R) = R^2/(W:ℝ) by ring, div_le_one pos]
    exact_mod_cast hw
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg R),last]

end PolylogExtractors.Mosaic

end
