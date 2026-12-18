module

public import ConductorDescent.Applications.MotionFrame
public import ConductorDescent.Applications.CrossCorrelation
public import ConductorDescent.Statements.ResidueWords
import ConductorDescent.Applications.MotionShift
import ConductorDescent.Applications.RootPowers
import ConductorDescent.Applications.ExponentDifferences
import Mathlib.Data.ZMod.Basic

/-!
# The five directions through the digit words

Parameter shifts by powers of the primitive anchor root add a
multiple of the height words to the low digits. The pooled
autocorrelation vanishes in each direction.
-/

public section

namespace ConductorDescent.Motion

/-- Add a scalar multiple of the height word. -/
@[expose]
def affine (u : ResidueWord) (U : Heights) (c : ZMod 5) : ResidueWord :=
  fun i => u i + c * (U i : ZMod 5)

/-- Autocorrelation at every parameter and every time lag. -/
@[expose]
def Pencil (U V : Heights) (u v : ResidueWord) : Prop :=
  ∀ c t, cross (affine u U c) (affine u U c) t + cross (affine v V c) (affine v V c) t = 0

variable {n : ℕ} {ζ : ℂ} {A B : CyclicTime 29 → ℂ} {U V : Heights}

private theorem digit_shift (hζ : IsPrimitiveRoot ζ (5 ^ (n + 1))) (c : ZMod 5)
    (a b : ℕ) (x : ℤ) (he : ζ ^ a * (ζ ^ c.val) ^ x = ζ ^ b) :
    (b : ZMod 5) = a + c * (x : ZMod 5) := by
  have hn := hζ.ne_zero (by positivity)
  have hp : ζ ^ ((b : ℤ) - (a + c.val * x)) = 1 := by
    rw [zpow_sub₀ hn, zpow_add₀ hn, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast,
      he, div_self (pow_ne_zero _ hn)]
  have hd : (↑(5 : ℕ) : ℤ) ∣ (b : ℤ) - (a + c.val * x) :=
    (Int.natCast_dvd_natCast.mpr (dvd_pow_self _ (Nat.succ_ne_zero n))).trans
      ((hζ.zpow_eq_one_iff_dvd _).mp hp)
  have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val, sub_eq_zero] using hx

theorem Frame.pencil (h : Frame A B U V (5 ^ (n + 1)))
    (hζ : IsPrimitiveRoot ζ (5 ^ (n + 1))) (e g : CyclicTime 29 → Fin (5 ^ (n + 1)))
    (he : ∀ i, A i = ζ ^ (e i).val) (hg : ∀ i, B i = ζ ^ (g i).val) :
    Pencil U V (fun i => (e i).val) (fun i => (g i).val) := by
  intro c t
  have hz : (ζ ^ c.val) ^ 5 ^ (n + 1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hp := ((h.family (by positivity)).shift (by positivity) hz).normalized
  obtain ⟨e', he'⟩ := row_exponents hζ hp.1.1
  obtain ⟨g', hg'⟩ := row_exponents hζ hp.1.2.1
  have ha (i) : ((e' i).val : ZMod 5) = (e i).val + c * (U i : ZMod 5) :=
    digit_shift hζ c _ _ _ (by rw [← he, ← he']; rfl)
  have hb (i) : ((g' i).val : ZMod 5) = (g i).val + c * (V i : ZMod 5) :=
    digit_shift hζ c _ _ _ (by rw [← hg, ← hg']; rfl)
  have hh := pooled_digit_autocorrelation hζ hp e' g' he' hg' t
  simp_rw [ha, hb] at hh
  exact hh

end ConductorDescent.Motion
