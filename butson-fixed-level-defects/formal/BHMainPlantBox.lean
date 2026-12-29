module

public import BHMainExceptionalCross
public import BHC5BalanceTensor
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

noncomputable section

namespace BHMain.Box
open BHT11Amplify BHT11Levels
open Butson.SheetMeasure.Physical
open scoped ComplexConjugate BigOperators

variable {I : Type} {k : ℕ} {z : ℂ}

/-- A four-entry rectangle of `H` has quotient `z`. -/
@[expose] def exhibits (H : Matrix I I ℂ) (z : ℂ) : Prop :=
  ∃ a b c d : I, H a c * H b d = H a d * H b c * z

theorem divides {H : Matrix I I ℂ} (hz : IsPrimitiveRoot z k)
    (box : exhibits H z) {m : ℕ} (hm : m ∈ attainable H) : k ∣ m := by
  obtain ⟨a,b,c,d,e⟩ := box
  obtain ⟨_,r,s,_,_,powers⟩ := hm
  let F (i j : I) := r i * H i j * s j
  have hp (i j : I) : F i j ^ m = 1 := powers i j
  have g : F a c * F b d = F a d * F b c * z := by
    calc
      _ = r a * r b * s c * s d * (H a c * H b d) := by dsimp [F]; ring
      _ = _ := by rw [e]; dsimp [F]; ring
  have t := congrArg (fun w : ℂ => w ^ m) g
  change (F a c * F b d)^m = (F a d * F b c * z)^m at t
  rw [mul_pow (F a c), mul_pow (F a d * F b c), mul_pow (F a d), hp, hp, hp, hp] at t
  exact hz.dvd_of_pow_eq_one m (by simpa using t.symm)

theorem least {H : Matrix I I ℂ} (hk : 0 < k) (hz : IsPrimitiveRoot z k)
    (pw : ∀ i j, H i j ^ k = 1) (box : exhibits H z) :
    IsLeast (attainable H) k := by
  refine ⟨⟨hk, fun _ => 1, fun _ => 1, ?_, ?_, ?_⟩, ?_⟩
  · intro i; simp
  · intro j; simp
  · intro i j; simpa using pw i j
  · intro m hm
    exact Nat.le_of_dvd hm.1 (divides hz box hm)

variable [Fintype I] [DecidableEq I]

theorem rows_gram {H : Matrix I I ℂ} (h : hadamard H) :
    Gram (fun i j => H i j) := by
  intro i t
  by_cases e : i = t
  · subst t; rw [ite_eq_left rfl]; exact h.2.1 i
  · rw [ite_eq_right e]; exact h.2.2 i t e

theorem balanced [Nonempty I] {H : Matrix I I ℂ} (h : hadamard H) :
    Balanced H := by
  refine ⟨h.1, rows_gram h, ?_⟩
  intro j b
  by_cases e : j = b
  · subst b
    rw [ite_eq_left rfl]
    simp_rw [h.1]
    simp
  · rw [ite_eq_right e]
    exact BHMain.Exceptional.columns h j b e

end BHMain.Box
