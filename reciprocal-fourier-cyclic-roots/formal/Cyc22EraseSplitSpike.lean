module

public import Cyc22EraseSplitCode

import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- The right hand side records a possible time label at a long
   hole. No disjointness between S and Y is imposed. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
open scoped BigOperators Classical
open Dyad

variable {q : ℂ} {k : ℕ}

/-- Character sum at the same shifted and scaled sample positions. -/
@[expose] def B (q : ℂ) (N : Finset F) (a : F → F) (m s y : F) : ℂ :=
  ∑ j ∈ N, chi q ((s-y)*a j + -(m*s))

/-- Diagonal character term supported at equality of the two positions. -/
@[expose] def spike (q : ℂ) (m s y : F) : ℂ := if y = s then chi q (-(m*s)) else 0

theorem code_side (q : ℂ) (k : ℕ) (N : Finset F) (a : F → F) (m s y : F) :
    Code q k (B q N a m s y) (side N a m k s y) := by
  let w (j : F) : ℤ := if j ∈ N then 1 else 0
  let h (j : F) := (s-y)*a j + -(m*s)
  have e : Finset.univ.filter (fun j : F => j ∈ N) = N := by ext; simp
  have c := code_finite (q := q) (k := k) w h
  have u (j : F) : (w j : ℂ) * chi q (h j) = if j ∈ N then chi q (h j) else 0 := by
    by_cases hj : j ∈ N <;> simp [w,hj]
  have v (j : F) : (w j : F) * (h j)^k = if j ∈ N then (h j)^k else 0 := by
    by_cases hj : j ∈ N <;> simp [w,hj]
  simp only [u,v,← Finset.sum_filter,e] at c
  exact c

theorem code_spike (q : ℂ) (k : ℕ) (m s y : F) :
    Code q k (11 * spike q m s y) 0 := by
  by_cases eqn : y = s
  · have c := code_finite (q := q) (k := k)
      (fun _ : Unit => (11:ℤ)) (fun _ => -(m*s))
    have e : (11:F) = 0 := by decide
    simpa [spike,eqn,e] using c
  · refine ⟨fun _ => 0,?_,?_⟩ <;> simp [spike,eqn]

theorem shared_rows (hq : IsPrimitiveRoot q 22) {S Y N : Finset F}
    (s₃ : S.card = 3) (y₃ : Y.card = 3) (n₄ : N.card = 4)
    {a : F → F} (inj : Function.Injective a) {m : F} (nz : m ≠ 0)
    (away : ∀ j ∈ N, a j ≠ 0 ∧ a j ≠ m)
    (cut : ∀ s ∈ S, ∀ t ∈ S, ∀ y ∈ Y, ∀ z ∈ Y,
      2 * ((B q N a m s y - B q N a m t y) - (B q N a m s z - B q N a m t z)) =
      11 * ((spike q m s y - spike q m t y) - (spike q m s z - spike q m t z))) :
    False := by
  refine shared_contradiction s₃ y₃ n₄ inj nz away ?_
  intro k lo hi s hs t ht y hy z hz
  have u := code_side q k N a m
  have v := code_spike q k m
  have left := (((u s y).sub (u t y)).sub ((u s z).sub (u t z))).scale 2
  have right := ((v s y).sub (v t y)).sub ((v s z).sub (v t z))
  have eqn := cut s hs t ht y hy z hz
  have reduced := left.read right hq (by linarith only [lo]) hi (by
    rw [show ((2:ℤ):ℂ) = 2 by norm_num,eqn]
    ring)
  have eq₂ : ((2:ℤ):F) = 2 := by decide
  simp only [eq₂,sub_zero] at reduced
  have e := (mul_eq_zero.mp reduced).resolve_left (show (2:F) ≠ 0 by decide)
  calc
    _ = (side N a m k s y - side N a m k t y) -
        (side N a m k s z - side N a m k t z) := by ring
    _ = 0 := e

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
end
