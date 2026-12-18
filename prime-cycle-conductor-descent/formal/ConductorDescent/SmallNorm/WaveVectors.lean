module

public import ConductorDescent.SmallNorm.WaveSign
import ConductorDescent.Applications.ProjectedEnergy

/-!
# A vector for each translate

The two powered rows with their two marks give twenty-two
coordinates. Supplement each translate by its own block of
orthogonal unit coordinates to raise the diagonal to twice the
prime. All off-diagonal products retain their original values.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Wave

open Boundary Finset ConductorDescent.Interval

universe u

variable {k q n : ℕ} {G : Type u} [Group G] [Fintype G] {A B L : G → ℂ}

private noncomputable def marked (A : G → ℂ) (x : G) : Option G → ℂ
  | none => 1
  | some z => A (z * x)

private theorem shifted (A : G → ℂ) (x t : G) :
    dotVec (marked A x) (marked A (x * t)) = 1 + autocorrelation A t := by
  rw [dotVec, Fintype.sum_option, autocorrelation]
  simp only [marked, star_one, one_mul]
  apply congrArg (fun z : ℂ => 1 + z)
  simpa only [Equiv.coe_mulRight, mul_assoc] using
    Equiv.sum_comp (Equiv.mulRight x) (fun z => A z * star (A (z * t)))

private theorem indicator (d : ℕ) [DecidableEq G] (x t : G) :
    dotVec (fun i : G × Fin d => if i.1 = x then 1 else 0)
      (fun i : G × Fin d => if i.1 = x * t then 1 else 0) =
      if t = 1 then (d : ℂ) else 0 := by
  by_cases ht : t = 1 <;> simp [dotVec, Fintype.sum_prod_type, apply_ite star, ht]

/-- Gram data of all translates of a pair, after padding. -/
structure Frame (q n : ℕ) (L : G → ℂ) {I : Type u} [Fintype I] (e : G → I → ℂ) : Prop where
  diagonal : ∀ x, dotVec (e x) (e x) = q * 2
  shift : ∀ x t, t ≠ 1 → dotVec (e x) (e (x * t)) = q * L t ^ n

theorem Source.frame (h : Source k q A B L) (cop : n.Coprime k) :
    ∃ (I : Type u) (_ : Fintype I) (e : G → I → ℂ), Frame q n L e := by
  classical
  let U (x : G) := A x ^ (q * n)
  let V (x : G) := B x ^ (q * n)
  let d := 2 * q - 22
  let I := (G × Fin d) ⊕ (Option G ⊕ Option G)
  let e (x : G) : I → ℂ :=
    Sum.elim (fun i => if i.1 = x then 1 else 0) (Sum.elim (marked U x) (marked V x))
  have eq (x t : G) :
      dotVec (e x) (e (x * t)) = (if t = 1 then (d : ℂ) else 0) +
        (autocorrelation U t + autocorrelation V t + 2) := by
    rw [dotVec, Fintype.sum_sum_type, Fintype.sum_sum_type]
    change dotVec (fun i : G × Fin d => if i.1 = x then 1 else 0)
      (fun i : G × Fin d => if i.1 = x * t then 1 else 0) +
      (dotVec (marked U x) (marked U (x * t)) + dotVec (marked V x) (marked V (x * t))) = _
    rw [indicator, shifted, shifted]
    ring
  refine ⟨I, inferInstance, e, ?_, ?_⟩
  · intro x
    have first : IsRow k U := fun x => letter_pow (h.pair.1 x)
    have second : IsRow k V := fun x => letter_pow (h.pair.2.1 x)
    have large := h.large
    have mag := eq x 1
    rw [mul_one, ite_eq_left rfl, diag h.odd h.size first, diag h.odd h.size second] at mag
    rw [mag, show d = 2 * q - 22 from rfl, Nat.cast_sub (by omega)]
    push_cast
    ring
  intro x t ne
  rw [eq, ite_eq_right ne, zero_add, ← h.transfer cop ne, powered_lag]

end ConductorDescent.SmallNorm.Time.Ten.Wave
