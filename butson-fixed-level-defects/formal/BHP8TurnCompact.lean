module

public import BHP8TurnPowers

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.OrderClosed

public section

/- A compact subgroup of circle pairs that contains a nonperiodic
   point contains every unit pair, by compactness and two-sided improvement. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.Turn
open Filter
open scoped Topology

theorem continuous_score (x : P) : Continuous (score x) := by
  change Continuous (fun y : P => x.1*y.1+x.2*y.2)
  exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)

theorem boxed {S : Set P} (g : System S) (cl : IsClosed S) : IsCompact S := by
  have i : IsCompact (Set.Icc (-1:ℝ) 1) := isCompact_Icc
  apply (i.prod i).of_isClosed_subset cl
  intro x hx
  have h := g.unit x hx
  unfold On at h
  change (-1 ≤ x.1 ∧ x.1 ≤ 1) ∧ (-1 ≤ x.2 ∧ x.2 ≤ 1)
  exact ⟨⟨by nlinarith only [h,sq_nonneg x.2,sq_nonneg (x.1+1)],
           by nlinarith only [h,sq_nonneg x.2,sq_nonneg (x.1-1)]⟩,
         ⟨by nlinarith only [h,sq_nonneg x.1,sq_nonneg (x.2+1)],
           by nlinarith only [h,sq_nonneg x.1,sq_nonneg (x.2-1)]⟩⟩

theorem crowd {S : Set P} (g : System S) (hc : IsCompact S)
    {x : P} (hx : x ∈ S) (infinite : ∀ n : ℕ, value x ^ (n+1) ≠ 1)
    (t : ℝ) (ht : t < 1) : ∃ d ∈ S, t < d.1 ∧ d.1 < 1 := by
  obtain ⟨y,hy,f,hf,cv⟩ := hc.tendsto_subseq (x := orbit x) (stays_in g hx)
  have lim : Tendsto (score y ∘ (orbit x ∘ f)) atTop (𝓝 1) := by
    rw [← self (g.unit _ hy)]
    exact ((continuous_score y).tendsto y).comp cv
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Filter.Tendsto.eventually_const_lt ht lim)
  have pick : ∃ n, N ≤ n ∧ y ≠ orbit x (f n) := by
    by_cases a : y = orbit x (f N)
    · refine ⟨N+1,Nat.le_succ N,?_⟩
      rw [a]
      exact separate (g.unit _ hx) infinite (hf (Nat.lt_succ_self N))
    · exact ⟨N,le_rfl,a⟩
  obtain ⟨n,hn,ne⟩ := pick
  have inS := stays_in g hx (f n)
  refine ⟨times (back y) (orbit x (f n)),g.compose _ (g.reverse _ hy) _ inS,?_⟩
  have read (v : P) : (times (back y) v).1 = score y v := by
    simp only [times,back,score,neg_mul,sub_neg_eq_add]
  rw [read]
  exact ⟨hN n hn,below (g.unit _ hy) (g.unit _ inS) ne⟩

theorem all {S : Set P} (g : System S) (cl : IsClosed S)
    {x : P} (hx : x ∈ S) (infinite : ∀ n : ℕ, value x ^ (n+1) ≠ 1)
    {p : P} (hp : On p) : p ∈ S := by
  have hc := boxed g cl
  obtain ⟨y,hy,best⟩ := hc.exists_isMaxOn ⟨x,hx⟩ (continuous_score p).continuousOn
  have h := nearest g (crowd g hc hx infinite) hp hy (isMaxOn_iff.mp best)
  exact h.symm ▸ hy

end Butson.EightMoment.Rotation.Circles.Turn
