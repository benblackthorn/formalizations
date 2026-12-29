module

public import BHP8PeakProjector
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Sequences

import Mathlib.Order.Filter.AtTopBot.Basic

public section

/- Positive words suffice. In the actual topology the closed monoid is
   inverse-closed by compact recurrence, not by adjoining extra letters. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open Filter
open scoped Topology

variable {G I : Type} [Group G] (gen : I → G)

theorem denseWord_append (xs ys : List I) :
    denseWord gen (xs ++ ys) = denseWord gen xs * denseWord gen ys := by
  induction xs with
  | nil => simp [denseWord]
  | cons x xs ih => rw [List.cons_append, denseWord, denseWord, ih, mul_assoc]

/-- Submonoid of products of generator words including the empty word. -/
def positiveWords : Submonoid G where
  carrier := Set.range (denseWord gen)
  one_mem' := ⟨[],rfl⟩
  mul_mem' := by
    rintro x y ⟨xs,rfl⟩ ⟨ys,rfl⟩
    exact ⟨xs ++ ys,denseWord_append gen xs ys⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Closure of the submonoid of finite generator words. -/
def wordHull : Submonoid G := (positiveWords gen).topologicalClosure

theorem hull_closed : IsClosed (wordHull gen : Set G) :=
  (positiveWords gen).isClosed_topologicalClosure

theorem hull_letter (i : I) : gen i ∈ wordHull gen := by
  apply (positiveWords gen).le_topologicalClosure
  exact ⟨[i],mul_one (gen i)⟩

theorem dense_of_hull (all : ∀ g : G, g ∈ wordHull gen) :
    DenseRange (denseWord gen) := by
  intro g
  have e : (wordHull gen : Set G) = closure (Set.range (denseWord gen)) :=
    (positiveWords gen).coe_topologicalClosure
  change g ∈ closure (Set.range (denseWord gen))
  rw [← e]
  exact all g

variable [CompactSpace G] [FirstCountableTopology G]

theorem hull_inv {x : G} (hx : x ∈ wordHull gen) : x⁻¹ ∈ wordHull gen := by
  obtain ⟨y,φ,hφ,l⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => x^n)
  have lt : Tendsto (fun i : ℕ => x^(φ i)) atTop (𝓝 y) := l
  have a := ((lt.mul (tendsto_const_nhds (x := x))).inv).mul
    (lt.comp (tendsto_add_atTop_nat 1))
  have b : (y * x)⁻¹ * y = x⁻¹ := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [b] at a
  apply (hull_closed gen).mem_of_tendsto a
  refine Eventually.of_forall fun i => ?_
  change (x^(φ i) * x)⁻¹ * x^(φ (i+1)) ∈ wordHull gen
  have step : φ i + 1 ≤ φ (i+1) := hφ (Nat.lt_succ_self i)
  let m := φ (i+1) - (φ i + 1)
  have decomp : x^(φ (i+1)) = (x^(φ i) * x) * x^m := by
    have e : φ i + 1 + m = φ (i+1) := by
      rw [add_comm]
      exact Nat.sub_add_cancel step
    rw [← pow_succ, ← pow_add, e]
  rw [decomp, ← mul_assoc, inv_mul_cancel, one_mul]
  exact (wordHull gen).pow_mem hx m

end Butson.EightMoment.PeakBridge
end
