module

import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import RFT41OrdinaryFine
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Compactness.Compact

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

theorem compact_simplex (n : ℕ) : CompactSpace (simplexQ.{u} n) :=
  inferInstanceAs (CompactSpace (ULift.{u} (bodyQ n)))

theorem vector_cont (n : ℕ) : Continuous (coQ.{u} n) :=
  continuous_pi (coQ_cont n)

theorem vector_inj (n : ℕ) : Function.Injective (coQ.{u} n) :=
  fun x y h => coQ_ext x y (congrFun h)

/-- Binary-cover version: closed pullback complements have a uniform
positive gap, also when one or both complements are empty. -/
theorem gap_pair (n : ℕ) {U V : Set (simplexQ.{u} n)}
    (hu : IsOpen U) (hv : IsOpen V) (hc : ∀ x, x ∈ U ∨ x ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y, x ∉ U → y ∉ V → ε ≤ dist (coQ n x) (coQ n y) := by
  let := compact_simplex.{u} n
  let g : simplexQ.{u} n × simplexQ.{u} n → ℝ :=
    fun p => dist (coQ n p.1) (coQ n p.2)
  have hg : Continuous g :=
    ((vector_cont n).comp continuous_fst).dist ((vector_cont n).comp continuous_snd)
  have hC : IsCompact (Uᶜ ×ˢ Vᶜ) :=
    hu.isClosed_compl.isCompact.prod hv.isClosed_compl.isCompact
  have hp : ∀ p ∈ Uᶜ ×ˢ Vᶜ, (0 : ℝ) < g p := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    apply dist_pos.mpr
    intro he
    have hxy : x = y := vector_inj n he
    subst y
    exact (hc x).elim hx hy
  obtain ⟨ε, he, he'⟩ := hC.exists_forall_le' hg.continuousOn hp
  exact ⟨ε, he, fun x y hx hy => he' (x, y) ⟨hx, hy⟩⟩

theorem thin_distance (d n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (f : simplexQ.{u} n ⟶ simplexQ.{u} d) (hf : ThinQ d n r f) (x y : simplexQ.{u} n) :
    dist (coQ d (f x)) (coQ d (f y)) ≤ r := by
  apply (dist_pi_le_iff hr).mpr
  intro i
  rw [Real.dist_eq]
  exact hf x y i

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
