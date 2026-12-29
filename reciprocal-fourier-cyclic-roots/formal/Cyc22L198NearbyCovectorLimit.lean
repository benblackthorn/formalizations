module

public import Cyc22L198Graph
public import Mathlib.Topology.Defs.Filter
import Cyc22L198FixedLabel
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Constructions

public section

namespace RF.CyclicRootRoles.At22.Nearby
open Filter
open scoped Topology BigOperators
noncomputable section
attribute [local irreducible] labels

/-- At an original circuit point, the annihilation rows, the chosen
    conormal pivot and the outside coordinates determine convergence of
    the entire covector. No choice of a projective subsequence is needed. -/
theorem normalized_covector_limit {h : Weight} {i : G} {m : Mark} {z : Pair} {r : Mask}
    (hr : r ∈ labels) (point : atBoundary h i m z) (read : reads z r)
    {ι : Type*} {l : Filter ι} {d : ι → Weight}
    (rows : ∀ᶠ t in l, dependence (d t) ∧ d t m = 1)
    (off : ∀ j, ¬selected r j → Tendsto (fun t => d t j) l (𝓝 0)) :
    Tendsto d l (𝓝 z.2) := by
  classical
  let L : Weight →ₗ[ℂ] Vec := LinearMap.pi (fun i =>
    ∑ j : Mark, coefficient j i • LinearMap.proj j)
  let P : Weight →ₗ[ℂ] Weight := LinearMap.pi (fun j =>
    if selected r j ∧ j ≠ m then 0 else LinearMap.proj j)
  let A := L.prod P
  have line (v : Weight) (k : G) : L v k = ∑ j : Mark, v j * coefficient j k := by
    simp [L, LinearMap.sum_apply, mul_comm]
  have pin (v : Weight) (j : Mark) :
      P v j = if selected r j ∧ j ≠ m then 0 else v j := by
    by_cases hj : selected r j ∧ j ≠ m <;> simp [P, hj]
  have hm : selected r m := (read.2 m).mp
    (fun e => one_ne_zero (point.2.1.symm.trans e))
  have ker : LinearMap.ker A = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    have av : A v = 0 := LinearMap.mem_ker.mp hv
    have dep : dependence v := by
      intro k
      have e : L v k = 0 := congrFun (congrArg Prod.fst av) k
      exact (line v k).symm.trans e
    have erase (j : Mark) (gone : ¬(selected r j ∧ j ≠ m)) : v j = 0 := by
      have e : P v j = 0 := congrFun (congrArg Prod.snd av) j
      rwa [pin, ite_eq_right gone] at e
    have c : circuitPoint r := by
      simp only [labels, Finset.mem_filter] at hr
      exact hr.2
    obtain ⟨u, _, support, _, axis⟩ := c.2.2.2
    obtain ⟨b, eq⟩ := axis v dep (fun j out => erase j (fun t => out t.1))
    have at_m : b * u m = 0 := (eq m).symm.trans (erase m (fun t => t.2 rfl))
    have bb : b = 0 := (mul_eq_zero.mp at_m).resolve_right ((support m).mpr hm)
    change v = 0
    funext j
    rw [eq j, bb, zero_mul]; rfl
  have lzero (v : Weight) (dep : dependence v) : L v = 0 := by
    funext k
    exact (line v k).trans (dep k)
  have vanish_L : Tendsto (fun t => L (d t)) l (𝓝 (L z.2)) := by
    rw [lzero _ (Literal.dependent point)]
    exact tendsto_const_nhds.congr' (rows.mono fun t ht => (lzero (d t) ht.1).symm)
  have converge_P : Tendsto (fun t => P (d t)) l (𝓝 (P z.2)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simp only [pin]
    by_cases keep : selected r j ∧ j ≠ m
    · simp only [ite_eq_left keep]
      exact tendsto_const_nhds
    simp only [ite_eq_right keep]
    by_cases at_m : j = m
    · subst j
      rw [point.2.1]
      exact tendsto_const_nhds.congr' (rows.mono fun _ ht => ht.2.symm)
    have out : ¬selected r j := fun hh => keep ⟨hh, at_m⟩
    rw [Literal.vanishing_outside read j out]
    exact off j out
  have image : Tendsto (fun t => A (d t)) l (𝓝 (A z.2)) :=
    vanish_L.prodMk_nhds converge_P
  have cont : ContinuousAt (A.leftInverse : Vec × Weight → Weight) (A z.2) :=
    A.leftInverse.continuous_of_finiteDimensional.continuousAt
  simpa only [Function.comp_def, A.leftInverse_apply_of_inj ker] using
    cont.tendsto.comp image

end
end RF.CyclicRootRoles.At22.Nearby
