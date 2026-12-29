module

public import Cyc22BandSevenMajorityFiveQuotient

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

/-- Sign positive on the first four columns and negative on the last three. -/
@[expose] def sideSign (j : Fin 7) : F₁₁ := if j.val < 4 then 1 else -1

/-- Five binomial coefficients followed by two sign-weighted coefficients. -/
@[expose] def columnBinom (x : ℕ) (s : F₁₁) (i : Fin 7) : F₁₁ :=
  Fin.addCases (fun r : Fin 5 => (x.choose r.val : F₁₁))
    (fun r : Fin 2 => s * (x.choose r.val : F₁₁)) i

/-- Five successive powers followed by two sign-weighted powers. -/
@[expose] def columnPower (x : ℕ) (s : F₁₁) (i : Fin 7) : F₁₁ :=
  Fin.addCases (fun r : Fin 5 => (x : F₁₁)^r.val)
    (fun r : Fin 2 => s * (x : F₁₁)^r.val) i

/-- Leading matrix of powers with the two column signs. -/
@[expose] def leading (b : Fin 7 → ℕ) : Matrix (Fin 7) (Fin 7) F₁₁ :=
  fun i j => columnPower (b j) (sideSign j) i

private theorem quotient_at_one (a b : Fin 7 → ℕ) (i j : Fin 7) :
    quotientBank (1 : F₁₁) a b i j = columnBinom (b j) (sideSign j) i := by
  have hl : longNodes (1 : F₁₁) a = fun _ => 0 := by funext i; simp [longNodes]
  have hs : shortNodes (1 : F₁₁) a = fun _ => 0 := by funext i; simp [shortNodes]
  refine Fin.addCases (m := 5) (n := 2) (fun r => ?_) (fun r => ?_) i
  · simp only [quotientBank,columnBinom,Fin.addCases_left,hl,reduced_zero]
  · by_cases hj : j.val < 4 <;>
      simp only [quotientBank,columnBinom,Fin.addCases_right,hs,reduced_zero,
        sideSign,hj,ite_true,ite_false,one_mul,neg_one_mul]

/-- The small Stirling transform from divided falling powers to powers.
It is multiplied on the left, so no inverse is used for necessity. -/
private def stirling : Matrix (Fin 7) (Fin 7) F₁₁ :=
  Matrix.of
    ![![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,1,2,0,0,0,0],
      ![0,1,6,6,0,0,0],![0,1,14,36,24,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1]]

private theorem multiply_column (x : Fin 11) (s : F₁₁) (i : Fin 7)
    (h : s = 1 ∨ s = -1) :
    (∑ l, stirling i l * columnBinom x.val s l) = columnPower x.val s i := by
  rcases h with rfl | rfl <;> fin_cases i <;> revert x <;> decide

theorem leading_zero {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) (a b : Fin 7 → ℕ)
    (hx : Function.Injective (fun i : Fin 5 => (a (i.castAdd 2) : F₁₁)))
    (hy : Function.Injective (fun i : Fin 2 => (a (Fin.natAdd 5 i) : F₁₁)))
    (hb : ∀ j, b j < 11) (hz : (bank ξ a b).det = 0) :
    (leading b).det = 0 := by
  have eq : stirling * quotientBank (1 : F₁₁) a b = leading b := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    simp only [quotient_at_one]
    exact multiply_column ⟨b j,hb j⟩ (sideSign j) i (by unfold sideSign; split <;> simp)
  rw [← eq,Matrix.det_mul,confluent hξ a b hx hy hz,mul_zero]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
