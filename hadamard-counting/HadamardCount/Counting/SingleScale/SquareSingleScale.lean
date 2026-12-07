/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.Counting.SingleScale.SparseAnchorCode
import HadamardCount.Counting.SingleScale.SmallOrders
import HadamardCount.Counting.SingleScale.SparseTableCost
public import HadamardCount.Counting.SingleScale.CodedAtScale
import HadamardCount.Counting.SingleScale.Thresholds

/-!
# The square single-scale bounds at every order

Two bounds that follow from `AnchorCodeEstimate` at every order `n ≥ 2`: the
trace-cap bound for square matrices with `tr G ≤ n²` (`squareTraceCap_of_estimate`),
and the bound `C n² log log(3 + n) / log(3 + n)` on `log max(1, count)` for the
realizations of `G` with coded rows (`coded_single`). Large orders use the scale and
thresholds of Step 1 of the proof of Theorem 3.3. Small orders use the bounds
`(2n + 1)^{n²}` and `2^{n²}`.
-/

public section

namespace HadamardCount.SingleScale

/-- Under `AnchorCodeEstimate`, the trace-cap bound for square matrices:
`log max(1, |𝒜(G; n, n)|) ≤ C n² (log log(3 + n))² / log(3 + n)` for `n ≥ 2` and
`0 ≤ tr G ≤ n²`. -/
theorem squareTraceCap_of_estimate (H : AnchorCodeEstimate) : Counting.SquareTraceCap := by
  obtain ⟨N,hN⟩ := CodeCountArithmetic.eventuallyLargeOrder
  let ok := fun (n : ℕ) (G : ZMat n n) => 0 ≤ Matrix.trace G ∧ ((Matrix.trace G:ℤ):ℝ) ≤
    (n:ℝ)^2
  have h := all_orders Counting.singleScaleTraceCapRate (fun n hn => (rates_pos (n:=n) hn).1)
    (fun n G => realizationCount n n G) ok (fun n => (2*n+1)^(n*n))
    (fun _ _ hg => box_bound hg.2) N 1084 (by norm_num)
  have hh : ∀ n ≥ N, ∀ G, ok n G →
      logCount (realizationCount n n G) ≤ 1084 * Counting.singleScaleTraceCapRate n := by
    intro n hn G hg
    have big := hN n hn
    let L := Real.log ((n:ℝ)+3)
    let e := Real.log L
    let R := L^2
    let w := L/10
    let b := Nat.floor (L/(10*e))
    let S := n/b+Nat.floor ((n:ℝ)*Real.log R/w)
    obtain ⟨hr,hw,hb,hs,hp⟩ := scale_costs big
    obtain ⟨h0,h1,h2,_,_⟩ := big
    have hsc := traceCap_at_scale H (by omega : 1≤n) hr hw hb (Nat.ceil L) G hg.2
    have hgf : 0≤anchorCodeFactor n b R w :=
      CodeCountArithmetic.anchorProjectionFactor_nonneg n b R w n
    have hpr := sparseTable_cost (S:=S) (F:=anchorCodeFactor n b R w) h0 rfl rfl h1 h2 hs hgf hp
    have hbd : (realizationCount n n G:ℝ) ≤ Real.exp (1084*(n:ℝ)^2*e^2/L) := hsc.trans hpr
    have hl : 0<L := lt_of_lt_of_le (by norm_num : (0:ℝ)<1000) h1
    have hlog := logCount_from_exp (by positivity : 0≤1084*(n:ℝ)^2*e^2/L) hbd
    simpa only [Counting.singleScaleTraceCapRate, e, L,
      add_comm (3 : ℝ) (n : ℝ), mul_div_assoc, mul_assoc] using hlog
  obtain ⟨C,hC,hall⟩ := h hh
  exact ⟨C,hC,fun n hn G h0 ht => hall n hn G ⟨h0,ht⟩⟩

/-- Under `AnchorCodeEstimate`, for some `C > 0` every `G` of order `n ≥ 2` has
`log max(1, codedCount n G) ≤ C n² log log(3 + n) / log(3 + n)`. -/
theorem coded_single (H : AnchorCodeEstimate) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 2≤n → ∀ G : ZMat n n,
      logCount (Counting.codedCount n G) ≤ C*Counting.singleScaleRate n := by
  obtain ⟨N,hN⟩ := CodeCountArithmetic.eventuallyLargeOrder
  have hh : ∀ n≥N, ∀ G : ZMat n n, True → logCount (Counting.codedCount n G) ≤
    1000*Counting.singleScaleRate n := by
    intro n hn G _
    have big := hN n hn
    obtain ⟨hr,hw,hb,_,hp⟩ := scale_costs big
    obtain ⟨h0,h1,h2,_,_⟩ := big
    have hp' := (coded_at_scale H (by omega : 1≤n) hr hw hb G).trans hp
    let L := Real.log ((n:ℝ)+3)
    let e := Real.log L
    have hL : 0<L := lt_of_lt_of_le (by norm_num) h1
    have he : 0<e := lt_of_lt_of_le (by norm_num) h2
    have hnon : 0≤1000*(n:ℝ)^2*e/L := by positivity
    have hlog := logCount_from_exp hnon (hp'.trans (two_exp hnon))
    simpa only [Counting.singleScaleRate, e, L,
      add_comm (3 : ℝ) (n : ℝ), mul_div_assoc, mul_assoc] using hlog
  obtain ⟨C,hC,hall⟩ := all_orders Counting.singleScaleRate (fun n hn => (rates_pos (n:=n) hn).2)
    Counting.codedCount (fun _ _ => True) (fun n => 2^(n*n))
    (fun n G _ => Counting.codedCount_le_two_pow n G) N 1000 (by norm_num) hh
  exact ⟨C,hC,fun n hn G => hall n hn G trivial⟩

end HadamardCount.SingleScale
