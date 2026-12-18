module

public import ConductorDescent.Further.AtFortyFour.Fibres.Cells
import Mathlib.Tactic.Linarith
import ConductorDescent.Boundary.Roots

/-!
# Energy on the four fibres

Sum the eleven lag equations along the cyclic factor. The two rows
together have fibre sums whose squared moduli total sixty-eight.
-/

public section

namespace ConductorDescent.FortyFour

open Finset Boundary

variable {G : Type*} [Fintype G] [CommGroup G] {k : Bool} {n : ℕ}

theorem plus_zero (k : Bool) (c : I) : plus k c 0 = c := by
  revert k c
  decide

omit [Fintype G] in
theorem origin_lag (f : Chart k G) : f.lag (0,0) = 1 := by
  apply mul_left_cancel (a := f.point (0,0))
  rw [f.move, plus_zero, add_zero, mul_one]

/-- Sum the eleven entries of row `A` in fibre `c`. -/
noncomputable def sums (f : Chart k G) (A : G → ℂ) (c : I) : ℂ :=
  ∑ j, A (f.point (c,j))

private theorem total (f : Chart k G) (A : G → ℂ) :
    (∑ j : J, autocorrelation A (f.lag (0,j))) =
      ((∑ c, ‖sums f A c‖ ^ 2 : ℝ) : ℂ) := by
  simp only [autocorrelation, ← Equiv.sum_comp f.point, Fintype.sum_prod_type,
    f.move, plus_zero, Complex.ofReal_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, sums,
    star_sum, sum_mul, sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  exact congrArg (A (f.point (c,i)) * ·)
    (Equiv.sum_comp (Equiv.addLeft i) (fun j => star (A (f.point (c,j)))))

private theorem at_zero {q : ℕ} {A : G → ℂ} (hq : q ≠ 0) (ha : IsRow q A) :
    autocorrelation A 1 = Fintype.card G := by
  have e (x : G) : A x * star (A x) = 1 := by
    rw [star_eq_inv hq (ha x), mul_inv_cancel₀ (letter_ne_zero hq (ha x))]
  simp only [autocorrelation, mul_one, e, sum_const, card_univ, nsmul_eq_mul]

theorem fibre_energy (H : Higher 3 n G) (f : Chart k G) :
    (∑ c, ‖sums f (powerRow H.root H.low) c‖ ^ 2) +
    (∑ c, ‖sums f (powerRow H.root H.high) c‖ ^ 2) = 68 := by
  let A := powerRow H.root H.low
  let B := powerRow H.root H.high
  have eq (j : J) : autocorrelation A (f.lag (0,j)) +
      autocorrelation B (f.lag (0,j)) = (if j = 0 then 90 else 0) - 2 := by
    by_cases h : j = 0
    · have pos : 3^(n+2) ≠ (0 : ℕ) := by positivity
      rw [ite_eq_left h, h, origin_lag, at_zero pos H.pair.1.1,
        at_zero pos H.pair.1.2.1, H.size]
      norm_num
    rw [ite_eq_right h, zero_sub]
    refine H.pair.1.2.2 _ fun e => h ?_
    exact congrArg Prod.snd (f.lag.injective (e.trans (origin_lag f).symm))
  have card : Fintype.card J = 11 := by simp [ZMod.card]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← total, ← total, ← sum_add_distrib]
  change (∑ j, (autocorrelation A (f.lag (0,j)) + autocorrelation B (f.lag (0,j)))) = _
  simp_rw [eq]
  rw [sum_sub_distrib]
  norm_num [card]

theorem varies (H : Higher 3 n G) (f : Chart k G) (c : I) :
    ¬∀ j, powerRow H.root H.high (f.point (c,j)) =
      powerRow H.root H.high (f.point (c,0)) := by
  intro same
  let B := powerRow H.root H.high
  have e : ‖sums f B c‖ ^ 2 = 121 := by
    have card : Fintype.card J = 11 := by simp [ZMod.card]
    have unit := Complex.norm_eq_one_of_pow_eq_one (H.pair.1.2.1 (f.point (c,0)))
      (show 3^(n+2) ≠ (0 : ℕ) by positivity)
    dsimp only at unit
    unfold sums B
    simp_rw [same]
    rw [sum_const, card_univ, card, nsmul_eq_mul, norm_mul, unit]
    norm_num
  have le : ‖sums f B c‖ ^ 2 ≤ ∑ i, ‖sums f B i‖ ^ 2 :=
    single_le_sum (f := fun i => ‖sums f B i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  have h : 0 ≤ ∑ i, ‖sums f (powerRow H.root H.low) i‖ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  dsimp only [B] at le e
  linarith [fibre_energy H f]

end ConductorDescent.FortyFour
