/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.SingleScale.SparseCode
import HadamardCount.Counting.CodeCountArithmetic

/-!
# From large orders to every order

If a count is at most a fixed `ceiling n` at every order and obeys
`log max(1, count) ≤ C r(n)` for large `n`, with a rate `r` positive for `n ≥ 2`, then it
obeys the same bound with a larger constant at every `n ≥ 2` (`all_orders`). When
`tr G ≤ n²`, every entry of a square realization of `G` lies in `[-n, n]`, so
`|𝒜(G; n, n)| ≤ (2n + 1)^{n²}` (`box_bound`).
-/

public section

namespace HadamardCount.SingleScale
open scoped BigOperators

/-- Both rates of Theorem 3.3 are positive for `n ≥ 2`. -/
theorem rates_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < Counting.singleScaleTraceCapRate n ∧ 0 < Counting.singleScaleRate n := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have h := Counting.loglog_positive n
  have hL : 0<Real.log (3+(n:ℝ)) := Real.log_pos (by linarith)
  unfold Counting.singleScaleRate Counting.singleScaleTraceCapRate
  constructor <;> positivity

/-- If `x ≤ e^v` with `v ≥ 0`, then `log max(1, x) ≤ v`. -/
theorem logCount_from_exp {x : ℕ} {v : ℝ} (hv : 0≤v) (h : (x:ℝ)≤Real.exp v) :
    logCount x ≤ v := by
  rw [← Real.log_exp v]
  apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  exact max_le (Real.one_le_exp hv) h

/-- Suppose that `rate(n) > 0` for every `n ≥ 2`. For matrices `G` with `ok n G`,
assume `f n G ≤ ceiling n` at every order and `log max(1, f n G) ≤ C rate(n)` for
`n ≥ N` with `C > 0`. Then some `A > 0` gives `log max(1, f n G) ≤ A rate(n)`
for every such matrix of order `n ≥ 2`. -/
theorem all_orders (rate : ℕ → ℝ) (hpos : ∀ n, 2≤n → 0<rate n)
    (f : (n : ℕ) → ZMat n n → ℕ) (ok : (n : ℕ) → ZMat n n → Prop)
    (ceiling : ℕ → ℕ) (hf : ∀ n G, ok n G → f n G ≤ ceiling n)
    (N : ℕ) (C : ℝ) (hC : 0<C)
    (large : ∀ n≥N, ∀ G, ok n G → logCount (f n G) ≤ C*rate n) :
    ∃ A : ℝ, 0<A ∧ ∀ n≥2, ∀ G, ok n G → logCount (f n G) ≤ A*rate n := by
  exact CodeCountArithmetic.bound_all_orders rate 2 hpos (fun n G => logCount (f n G)) ok
    (fun n => logCount (ceiling n)) (fun n G h => Counting.logCount_mono (hf n G h)) N C hC large

/-- If `tr G ≤ n²`, then `|𝒜(G; n, n)| ≤ (2n + 1)^{n²}`. -/
theorem box_bound {n : ℕ} {G : ZMat n n} (ht : ((Matrix.trace G : ℤ):ℝ) ≤ (n:ℝ)^2) :
    realizationCount n n G ≤ (2*n+1)^(n*n) := by
  let f : ZMat n n → (Fin n → Fin n → Letter n) := fun X i j => put n (X i j)
  have he {X : ZMat n n} (hx : X ∈ realizations n n G) : natNormSq X ≤ n^2 := by
    have h : Matrix.trace G ≤ (n:ℤ)^2 := by exact_mod_cast ht
    have g : rowGram X = G := hx
    rw [← g,← natNormSq_cast] at h; exact_mod_cast h
  have inj : Set.InjOn f (realizations n n G) := by
    intro X hX Y hY h
    funext i j
    have hj := congrArg (fun a : Fin n → Fin n → Letter n => get n (a i j)) h
    simpa only [f,get_put (entry_abs_le (he hX) (i,j)),
      get_put (entry_abs_le (he hY) (i,j))] using hj
  calc realizationCount n n G = (f '' realizations n n G).ncard := inj.ncard_image.symm
       _ ≤ (Set.univ : Set (Fin n → Fin n → Letter n)).ncard :=
         Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
       _ = _ := by simp [Letter,←pow_mul]

end HadamardCount.SingleScale
