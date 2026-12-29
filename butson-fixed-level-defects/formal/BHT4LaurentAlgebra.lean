module

public import BHT4FourPhases
public import Mathlib.Topology.Algebra.Monoid

public section

/- The finite Laurent algebra on the very same Four and character
   as FourDensity. No convergence, coefficient uniqueness or Haar input. -/
namespace BHT4Block.Density

open BHP3CRT.Cubic.Quintic.Phases

/-- Complex-valued character with four integer frequencies. -/
@[expose] noncomputable def mode (a b c d : ℤ) (t : Four) : ℂ :=
  character t a b c d

theorem mode_zero (t : Four) : mode 0 0 0 0 t = 1 := by
  simp only [mode, character, zpow_zero, one_mul, Circle.coe_one]

theorem mode_product (a b c d : ℤ) (x y : Four) :
    mode a b c d (x*y) = mode a b c d x * mode a b c d y := by
  have key : character (x*y) a b c d =
      character x a b c d * character y a b c d := by
    change ((x.1.1*y.1.1)^a * (x.1.2*y.1.2)^b) *
      ((x.2.1*y.2.1)^c * (x.2.2*y.2.2)^d) = _
    simp only [mul_zpow, character]
    ac_rfl
  unfold mode
  rw [key, Circle.coe_mul]

theorem mode_add (a b c d i j k l : ℤ) (x : Four) :
    mode (a+i) (b+j) (c+k) (d+l) x = mode a b c d x * mode i j k l x := by
  have key : character x (a+i) (b+j) (c+k) (d+l) =
      character x a b c d * character x i j k l := by
    simp only [character, zpow_add]
    ac_rfl
  unfold mode
  rw [key, Circle.coe_mul]

theorem mode_conj (a b c d : ℤ) (x : Four) :
    starRingEnd ℂ (mode a b c d x) = mode (-a) (-b) (-c) (-d) x := by
  have key : character x (-a) (-b) (-c) (-d) = (character x a b c d)⁻¹ := by
    simp only [character, zpow_neg, mul_inv_rev]
    ac_rfl
  unfold mode
  rw [key, Circle.coe_inv_eq_conj]

private theorem zcontinuous {f : Four → Circle} (h : Continuous f) (n : ℤ) :
    Continuous (fun x => (f x)^n) := by
  cases n with
  | ofNat k =>
    change Continuous (fun x => (f x)^(k : ℤ))
    simp only [zpow_natCast]
    exact h.pow k
  | negSucc k =>
    change Continuous (fun x => (f x)^(-((k+1 : ℕ) : ℤ)))
    simp only [zpow_neg, zpow_natCast]
    exact (h.pow (k+1)).inv

theorem continuous_mode (a b c d : ℤ) : Continuous (mode a b c d) := by
  have u : Continuous (fun x : Four => x.1.1) := continuous_fst.comp continuous_fst
  have v : Continuous (fun x : Four => x.1.2) := continuous_snd.comp continuous_fst
  have w : Continuous (fun x : Four => x.2.1) := continuous_fst.comp continuous_snd
  have z : Continuous (fun x : Four => x.2.2) := continuous_snd.comp continuous_snd
  exact (((zcontinuous u a).mul (zcontinuous v b)).mul
    ((zcontinuous w c).mul (zcontinuous z d))).subtypeVal

/-- Finite sums of scalar multiples of characters of the four-torus. -/
inductive Laurent : (Four → ℂ) → Prop
  | wave (z : ℂ) (a b c d : ℤ) : Laurent (fun t => z * mode a b c d t)
  | add {f g : Four → ℂ} : Laurent f → Laurent g → Laurent (fun t => f t + g t)

namespace Laurent

theorem constant (z : ℂ) : Laurent (fun _ => z) := by
  simpa only [mode_zero, mul_one] using wave z 0 0 0 0

theorem pure_mode (a b c d : ℤ) : Laurent (mode a b c d) := by
  simpa only [one_mul] using wave 1 a b c d

private theorem wave_mul (z : ℂ) (a b c d : ℤ) {g : Four → ℂ} (hg : Laurent g) :
    Laurent (fun t => z * mode a b c d t * g t) := by
  induction hg with
  | wave y i j k l =>
    have key : (fun t => z * mode a b c d t * (y * mode i j k l t)) =
        (fun t => z * y * mode (a+i) (b+j) (c+k) (d+l) t) := by
      funext t
      rw [mode_add]
      ac_rfl
    rw [key]
    exact wave _ _ _ _ _
  | add _ _ hf hh =>
    simp only [mul_add]
    exact add hf hh

theorem mul {f g : Four → ℂ} (hf : Laurent f) (hg : Laurent g) :
    Laurent (fun t => f t * g t) := by
  induction hf with
  | wave z a b c d => exact wave_mul z a b c d hg
  | add _ _ hu hv =>
    simp only [add_mul]
    exact add hu hv

theorem conjugate {f : Four → ℂ} (hf : Laurent f) :
    Laurent (fun t => starRingEnd ℂ (f t)) := by
  induction hf with
  | wave z a b c d =>
    simp only [map_mul, mode_conj]
    exact wave _ _ _ _ _
  | add _ _ hu hv =>
    simp only [map_add]
    exact add hu hv

end Laurent
end BHT4Block.Density
