module

public import Cyc22L198NearbyLocal
public import Mathlib.Topology.Defs.Filter
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Separation.Basic

public section

namespace RF.CyclicRootRoles.At22.Nearby
open MvPolynomial Filter
open scoped Topology
noncomputable section

/-- A single neighbourhood works for the full saturated ideal, not only
    each individual row or the selected square system separately. -/
theorem nearby_graph_rows {h : Weight} {i : G} {m : Mark} {z : Pair}
    (point : atBoundary h i m z) (one : localUnitLength h i m z) :
    ∃ s b : Option Slot → Ambient,
      let F : Option Slot → Ambient := fun j =>
        s j * (X (.some j) - C (evaluateAt z (.some j))) - epsVar * b j
      (∀ j, eval (evaluateAt z) (s j) ≠ 0) ∧
      (∀ j, F j ∈ graphClosure h i m) ∧
      ∀ᶠ y in 𝓝 (evaluateAt z),
        (∀ f ∈ graphClosure h i m, eval y f = 0) ↔ ∀ j, eval y (F j) = 0 := by
  classical
  let I := graphClosure h i m
  let p := RingHom.ker (eval (evaluateAt z))
  let : p.IsPrime := RingHom.ker_isPrime (eval (evaluateAt z))
  let S := Localization.AtPrime p
  let a := algebraMap Ambient S
  obtain ⟨s, b, hs, hi, same⟩ := chart_local_generation point one (S := S)
  let F (j : Option Slot) :=
    s j * (X (.some j) - C (evaluateAt z (.some j))) - epsVar * b j
  let J := Ideal.span (Set.range F)
  have eq : I.map a = J.map a := same
  refine ⟨s, b, hs, hi, ?_⟩
  have fg : I.FG := IsNoetherian.noetherian _
  obtain ⟨T, hT⟩ := fg
  have clear (f : ↥T) : ∃ d : Ambient, d ∈ p.primeCompl ∧ d * f.val ∈ J := by
    apply (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl S J f.val).mp
    rw [← eq]
    apply Ideal.mem_map_of_mem
    rw [← hT]
    exact Ideal.subset_span f.property
  let d (f : ↥T) := Classical.choose (clear f)
  have denom (f : ↥T) :
      eval (evaluateAt z) (d f) ≠ 0 ∧ d f * f.val ∈ J :=
    Classical.choose_spec (clear f)
  have good : ∀ᶠ y in 𝓝 (evaluateAt z), ∀ f : ↥T, eval y (d f) ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro f
    have cont : ContinuousAt (fun y => eval y (d f)) (evaluateAt z) :=
      (AnalyticOnNhd.eval_mvPolynomial (d f) _ (Set.mem_univ _)).continuousAt
    exact cont.eventually_ne (denom f).1
  refine good.mono fun y hy => ⟨fun all j => all _ (hi j), ?_⟩
  intro rows f hf
  have jker : J ≤ RingHom.ker (eval y) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact rows j
  have iker : I ≤ RingHom.ker (eval y) := by
    rw [← hT]
    apply Ideal.span_le.mpr
    intro v hv
    have test : eval y (d ⟨v,hv⟩ * v) = 0 := jker (denom ⟨v,hv⟩).2
    rw [map_mul] at test
    exact (mul_eq_zero.mp test).resolve_left (hy ⟨v,hv⟩)
  exact iker hf

end
end RF.CyclicRootRoles.At22.Nearby
