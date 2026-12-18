module

public import ConductorDescent.Applications.QuarterWeight

/-!
# Two comparisons modulo a power of two

The symmetric coefficients are used with the real part
and the antisymmetric coefficients with the imaginary part.
Only the displayed identities enter the proof. The comparisons
need not distinguish every pair of charge differences.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

/-- Symmetric coefficients for the real part. -/
@[expose]
def evenWeight (d : ℕ) : ℕ :=
  [183103990644, 500690137364, 404357917075, 468892705185, 31286059286,
    399581281312, 967051181551, 711402698038, 924851834850, 838423708152,
    58622537254, 961083796975, 789029728180, 789029728180, 961083796975,
    58622537254, 838423708152, 924851834850, 711402698038, 967051181551,
    399581281312, 31286059286, 468892705185, 404357917075, 500690137364].getD d 0

/-- Antisymmetric coefficients for the imaginary part. -/
@[expose]
def oddWeight (d : ℕ) : ℕ :=
  [0, 758015065839, 588985763776, 320930222456, 6199724676,
    309278762548, 357746362798, 1052676231998, 835991519075, 399754353715,
    277090913910, 389704277530, 614771373533, 484740254243, 709807350246,
    822420713866, 699757274061, 263520108701, 46835395778, 741765264978,
    790232865228, 1093311903100, 778581405320, 510525864000, 341496561937].getD d 0

theorem even_balanced : Balanced evenWeight := by
  unfold Balanced
  decide +kernel

theorem odd_balanced : Balanced oddWeight := by
  unfold Balanced
  decide +kernel

theorem even_lt (d : Digit 5) : evenWeight d.val < 2^40 := by
  revert d
  decide +kernel

theorem odd_lt (d : Digit 5) : oddWeight d.val < 2^40 := by
  revert d
  decide +kernel

theorem symmetric (d : Digit 5) : evenWeight (-d).val = evenWeight d.val := by
  revert d
  decide +kernel

theorem antisymmetric (d : Digit 5) : tone oddWeight (-d) = -tone oddWeight d := by
  revert d
  decide +kernel

/-- Target for a matched pair in the real comparison. -/
@[expose]
def target := (50 * evenWeight 0) % 2^40

theorem target_eq : (target : Value) = 50*tone evenWeight 0 := by
  rw [target, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]
  rfl

end ConductorDescent.Pentagon.Quarter
