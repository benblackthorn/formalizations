module

public import BHMinimalityStatement
import BHMinimalityTransport
import BHMinimalityLevels
import BHP7QuadraticComparison

public section

noncomputable section

namespace BHMinimality

open Butson.EightGap
open BHT11Amplify (hadamard gap rational)
open BHT11Levels (attainable)
open BHPrintedPair.P8 (base)
open BHP7Quadratic (Axis six product realHadamard comparison)

/-- Remove the order-one tensor factor in the quadratic comparison. -/
private theorem opening_gap : gap base = 3 := by
  let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 1
  have hk : realHadamard K := by
    refine ⟨fun _ _ => Or.inl rfl, ?_⟩
    intro i j
    simp [K, Subsingleton.elim i j]
  let e : Axis 1 ≃ Fin 6 :=
    { toFun := Prod.snd
      invFun := fun j => (0, j)
      left_inv := fun i => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl }
  have mono : Monomial (product K) base := by
    refine ⟨e, e, fun _ => 1, fun _ => 1, fun _ => by simp, fun _ => by simp, ?_⟩
    intro i j
    simp [product, K, e, show six = base from rfl]
  have h := comparison.1 1 (by decide) K hk
  have g : (Fintype.card (Axis 1)) ^ 2 = 12 * gap (product K) := h.2.2.2.2
  have reduce : gap (product K) = gap base := by
    rw [gap, gap, rational, rational, monomial_full _ mono, monomial_full _ mono]
  rw [h.2.1, reduce] at g
  omega

private theorem bound {H : Matrix (Fin 6) (Fin 6) ℂ}
    (hh : hadamard H) (strict : 0 < gap H) {k : ℕ} (att : k ∈ attainable H) : 8 ≤ k := by
  by_contra! lt
  have eq := (lower_levels H hh (Fintype.card_fin 6)).2.2 k att lt
  exact strict.ne' (no_gap eq)

theorem opening : witness := by
  have core : Core base := by
    change Core six
    rw [BHP7Quadratic.six_read]
    exact Spin.Digits.Six.physical Spin.Digits.Six.literalRoot_primitive
  have hh : hadamard base :=
    ⟨core.balanced.flat, fun i => by simpa using core.rows i i,
      fun i k ne => by simpa [ne] using core.rows i k⟩
  have strict : 0 < gap base := by rw [opening_gap]; decide
  refine ⟨hh, ⟨?_, fun _ att => bound hh strict att⟩, opening_gap⟩
  refine ⟨by decide, fun _ => 1, fun _ => 1, fun _ => by simp, fun _ => by simp, ?_⟩
  intro i j
  simpa using core.eighth i j

theorem level : leastLevel := by
  obtain ⟨hh, att, eq⟩ := opening
  refine ⟨⟨base, hh, att, by rw [eq]; decide⟩, ?_⟩
  rintro k ⟨H, h, hk, strict⟩
  exact bound h strict hk.1

end BHMinimality
end
