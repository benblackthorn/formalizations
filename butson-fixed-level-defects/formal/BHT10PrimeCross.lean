module

public import BHT10PrimeRead

public section

/- The actual mixed equation submodule, not a dimension comparison. -/
noncomputable section

namespace BHT10.Fourier
open Physical

variable {p : ℕ} [Fact p.Prime]

private theorem wave_add (f g : ZMod p → ℝ) (d : ZMod p) :
    wave (fun a => f a + g a) d = wave f d + wave g d := by
  simp only [wave, ft, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]

private theorem wave_scale (t : ℝ) (f : ZMod p → ℝ) (d : ZMod p) :
    wave (fun a => t • f a) d = t • wave f d := by
  simp only [wave, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
  exact ft_smul (t : ℂ) (fun a => (f a : ℂ)) d

private theorem left_add (A C : Sheet p) :
    leftRead (A + C) = leftRead A + leftRead C := by
  funext x
  simp only [leftRead, Pi.add_apply, wave_add]

private theorem right_add (B D : Sheet p) :
    rightRead (B + D) = rightRead B + rightRead D := by
  funext x
  simp only [rightRead, Pi.add_apply, wave_add]

private theorem left_scale (t : ℝ) (A : Sheet p) :
    leftRead (t • A) = t • leftRead A := by
  funext x
  simp only [leftRead, Pi.smul_apply, wave_scale]

private theorem right_scale (t : ℝ) (B : Sheet p) :
    rightRead (t • B) = t • rightRead B := by
  funext x
  simp only [rightRead, Pi.smul_apply, wave_scale]

/-- Real pairs of difference arrays satisfying the mixed row equations. -/
@[expose] def cross (p : ℕ) [Fact p.Prime] : Submodule ℝ (Sheet p × Sheet p) where
  carrier := {v | valid v.1 v.2}
  zero_mem' := by
    change valid (0 : Sheet p) 0
    intro a b
    simp
  add_mem' := by
    intro x y hx hy
    change valid x.1 x.2 at hx
    change valid y.1 y.2 at hy
    change valid (x.1 + y.1) (x.2 + y.2)
    rw [valid_read, left_add, right_add, (valid_read _ _).mp hx, (valid_read _ _).mp hy]
  smul_mem' := by
    intro t x hx
    change valid x.1 x.2 at hx
    change valid (t • x.1) (t • x.2)
    rw [valid_read, left_scale, right_scale, (valid_read _ _).mp hx]

theorem cross_read (v : cross p) : leftRead v.val.1 = rightRead v.val.2 :=
  (valid_read _ _).mp v.property

/-- Read the common Fourier array from the first member of a compatible pair. -/
def forward (v : cross p) : mixed (ZMod p) :=
  ⟨leftRead v.val.1, read_rule (A := v.val.1) (B := v.val.2) v.property⟩

/-- Reconstruct a compatible pair from a Fourier array satisfying both reflection rules. -/
def inverse (w : mixed (ZMod p)) : cross p :=
  ⟨(recoverLeft w, recoverRight w),
    (valid_read _ _).mpr ((left_back w).trans (right_back w).symm)⟩

/-- Linear equivalence between mixed row equations and the two Fourier reflection laws. -/
def transfer (p : ℕ) [Fact p.Prime] : cross p ≃ₗ[ℝ] mixed (ZMod p) where
  toFun := forward
  invFun := inverse
  left_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · exact left_inj (left_back (forward v))
    · exact right_inj ((right_back (forward v)).trans (cross_read v))
  right_inv w := Subtype.ext (left_back w)
  map_add' x y := Subtype.ext (left_add x.val.1 y.val.1)
  map_smul' t x := Subtype.ext (left_scale t x.val.1)

end BHT10.Fourier
