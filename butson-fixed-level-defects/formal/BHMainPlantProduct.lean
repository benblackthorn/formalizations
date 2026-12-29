module

public import BHMainPlantPair

public section

noncomputable section

namespace BHMain.Box
open BHT11Amplify BHT11Levels
open Butson.TensorScale.Literal (pair)
open Butson.SheetMeasure
open Butson.SheetMeasure.Physical
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I] {k r : ℕ}
variable {z : ℂ} {H : Matrix I I ℂ}

theorem tensor_exhibits (hr : 0 < r) (box : exhibits H z) :
    exhibits (Moments.tensor r H) z := by
  obtain ⟨a,b,c,d,e⟩ := box
  let t₀ : Fin r := ⟨0,hr⟩
  let i (t : Fin r) := if t = t₀ then a else b
  let j (t : Fin r) := if t = t₀ then c else d
  refine ⟨i, fun _ => b, j, fun _ => d, ?_⟩
  change (∏ t : Fin r, H (i t) (j t)) * (∏ _ : Fin r, H b d) =
    (∏ t : Fin r, H (i t) d) * (∏ t : Fin r, H b (j t)) * z
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ t : Fin r, (H (i t) d * H b (j t)) * (if t = t₀ then z else 1) := by
      apply Finset.prod_congr rfl
      intro t _
      by_cases h : t = t₀
      · simpa [i, j, h] using e
      · simp [i, j, h]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp

theorem tensor_power (pw : ∀ i j, H i j ^ k = 1) (i j : Fin r → I) :
    Moments.tensor r H i j ^ k = 1 := by
  change (∏ t : Fin r, H (i t) (j t)) ^ k = 1
  rw [← Finset.prod_pow]
  simp [pw]

theorem paired_exact [Nonempty I] (hk : 0 < k) (hr : 0 < r)
    (hz : IsPrimitiveRoot z k) (hh : hadamard H)
    (pw : ∀ i j, H i j ^ k = 1) (box : exhibits H z) :
    Balanced (Moments.tensor r (pair H)) ∧
    (∀ i j, Moments.tensor r (pair H) i j ^ k = 1) ∧
    IsLeast (attainable (Moments.tensor r (pair H))) k := by
  have powers := tensor_power (r:=r) (Butson.TensorScale.Literal.pair_roots pw)
  refine ⟨?_, powers, least hk hz powers (tensor_exhibits hr (pair_exhibits box))⟩
  apply balanced_tensor
  exact pair_balanced hh

end BHMain.Box
