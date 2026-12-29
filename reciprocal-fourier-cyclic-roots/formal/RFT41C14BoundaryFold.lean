module

import RFT41C14SixSplitLift
public import RFT41C14BoundarySingle

public section

/- A single integral character relation propagates to every nontrivial
   seventh wave. No irreducibility over a finite field is used. -/
open RF.T41.Fourteen renaming seven_root → wave_primitive

noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

open Polynomial

theorem sum_seven {R : Type} [AddCommMonoid R] (f : K → R) :
    (∑ t : K, f t) =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) := by
  rw [show (Finset.univ:Layer) = {0,1,2,3,4,5,6} by decide,
    Finset.sum_insert (by decide : (0:K) ∉ ({1,2,3,4,5,6}:Finset K)),
    Finset.sum_insert (by decide : (1:K) ∉ ({2,3,4,5,6}:Finset K)),
    Finset.sum_insert (by decide : (2:K) ∉ ({3,4,5,6}:Finset K)),
    Finset.sum_insert (by decide : (3:K) ∉ ({4,5,6}:Finset K)),
    Finset.sum_insert (by decide : (4:K) ∉ ({5,6}:Finset K)),
    Finset.sum_insert (by decide : (5:K) ∉ ({6}:Finset K)),Finset.sum_singleton]

theorem power_sum {k : ℕ} (lo : 1 ≤ k) (hi : k ≤ 5) :
    (∑ t : K, t^k) = 0 := by
  rw [sum_seven]
  have c : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl <;> decide

private theorem root_seven (hq : IsPrimitiveRoot q 14) (j : K) (hj : j ≠ 0) :
    aeval (ψ q j) (cyclotomic 7 ℤ) = 0 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [cyclotomic_prime,map_sum]
  have eq : (Finset.range 7) = {0,1,2,3,4,5,6} := by decide
  rw [eq,
    Finset.sum_insert (by decide : (0:ℕ) ∉ ({1,2,3,4,5,6}:Finset ℕ)),
    Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,6}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,6}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,6}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,6}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({6}:Finset ℕ)),Finset.sum_singleton]
  have w := wave_sum hq j
  rw [ite_eq_right hj,sum_seven] at w
  simp only [map_pow,aeval_X,ψ_pow hq]
  simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using w

/-- Polynomial with the specified integer coefficients at degrees zero through six. -/
def integral (a : K → ℤ) : ℤ[X] := ∑ t, C (a t) * X^t.val

private theorem push (hq : IsPrimitiveRoot q 14) (a : K → ℤ) (j : K) :
    aeval (ψ q j) (integral a) = image q (fun i => (a i : ℂ)) j := by
  rw [integral,map_sum,image_eq hq]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_mul,map_pow,aeval_X,ψ_pow hq,ZMod.natCast_zmod_val,mul_comm j t]
  simp [mul_comm]

theorem equal_fold (hq : IsPrimitiveRoot q 14) (a : K → ℤ)
    (zero : (∑ t : K, (a t:ℂ)*ψ q t) = 0) (p : K) : a p = a 0 := by
  let y := fun i => (a i : ℂ)
  have z : aeval (-q) (integral a) = 0 := by
    simpa [integral,map_sum,ψ] using zero
  have dv : cyclotomic 7 ℤ ∣ integral a := by
    rw [cyclotomic_eq_minpoly (wave_primitive hq) (by decide)]
    exact minpoly.isIntegrallyClosed_dvd ((wave_primitive hq).isIntegral (by decide)) z
  obtain ⟨P,defn⟩ := dv
  have vanish (j : K) (hj : j ≠ 0) : image q y j = 0 := by
    unfold y
    rw [← push hq a j,defn,map_mul,root_seven hq j hj,zero_mul]
  have same : (7:ℂ)*y p = 7*y 0 := by
    rw [← inverse hq y p,← inverse hq y 0]
    apply Finset.sum_congr rfl
    intro j _
    by_cases j0 : j = 0
    · rw [j0,mul_zero,mul_zero]
    · rw [vanish j j0,mul_zero,mul_zero]
  have eq : (a p:ℂ) = (a 0:ℂ) := mul_left_cancel₀ (by norm_num : (7:ℂ) ≠ 0) same
  exact_mod_cast eq

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
