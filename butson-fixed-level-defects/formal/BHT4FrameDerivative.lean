module

public import BHT4LampRates
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic

public section

/- Convert only the matrix entries of a germ to scalar derivatives.
   The chosen phase function is not assumed continuous or differentiable. -/
namespace BHT4Block.Physical.Frame

open Filter BHT4Block.Velocity
open BHP3CRT.Cubic.Quintic.Phases BHP3Rect.Spectrum
open BHP3Rect (Site)
open scoped Topology

variable {a : Full} (D : Frame a)

/-- Express a physical matrix in the spectral basis for the tenth power. -/
noncomputable def box : Space →ₗ[ℝ] Matrix Pack Pack ℂ where
  toFun X := D.L * X * D.E
  map_add' X Y := by
    change D.L * (X + Y) * D.E = D.L * X * D.E + D.L * Y * D.E
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by
    change D.L * (r • X) * D.E = r • (D.L * X * D.E)
    rw [Matrix.mul_smul, Matrix.smul_mul]

theorem decode (X : Space) : D.E * D.box X * D.L = X := by
  change D.E * (D.L * X * D.E) * D.L = X
  rw [← Matrix.mul_assoc D.E,← Matrix.mul_assoc D.E,D.front,Matrix.one_mul,
    Matrix.mul_assoc,D.front,Matrix.mul_one]

theorem box_injective : Function.Injective D.box := by
  intro X Y h
  rw [← D.decode X,← D.decode Y,h]

theorem box_mul (X Y : Space) : D.box (X*Y) = D.box X * D.box Y := by
  change D.L * (X*Y) * D.E = (D.L * X * D.E) * (D.L * Y * D.E)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D.E D.L,D.front,Matrix.one_mul]

theorem box_slice (v : Pack → ℂ) :
    D.box (slice D.E D.L v) = Matrix.diagonal v := recover D.back v

private theorem entry_jet {x : ℝ → Space} {X : Space} (d : Jet x X) (i j : Pack) :
    HasDerivAt (fun t => D.box (x t) i j) (D.box X i j) 0 := by
  change HasDerivAt (fun t => (D.L * x t * D.E) i j) ((D.L * X * D.E) i j) 0
  simp only [Matrix.mul_apply]
  refine HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun (k : Site) (t : ℝ) => (∑ q, D.L i q * x t q k) * D.E k j)
    (A' := fun k => (∑ q, D.L i q * X q k) * D.E k j) ?_
  intro k _
  have h : HasDerivAt (fun t => ∑ q, D.L i q * x t q k)
      (∑ q, D.L i q * X q k) 0 := by
    refine HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun (q : Site) (t : ℝ) => D.L i q * x t q k)
      (A' := fun q => D.L i q * X q k) ?_
    exact fun q _ => (d.entry q k).const_mul (D.L i q)
  exact h.mul_const (D.E k j)

theorem diagonal_germ {X : Space} (hx : X ∈ germs (cyclic a)) :
    ∃ q : ℝ → Four, q 0 = 1 ∧ ∀ i j : Pack,
      HasDerivAt (fun t => Matrix.diagonal (phase (q t)) i j) (D.box X i j) 0 := by
  classical
  obtain ⟨x,start,inside,d⟩ := mem_germs.mp hx
  have unflatten : Continuous (fun w : Entries => (Matrix.of w : Space)) := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply j).comp (continuous_apply i)
  have near : Tendsto x (𝓝 0) (𝓝 1) := by
    have v : HasDerivAt (fun t => flat (x t)) (flat X) 0 := d
    have h := (unflatten.tendsto (flat (x 0))).comp v.continuousAt.tendsto
    change Tendsto x (𝓝 0) (𝓝 (x 0)) at h
    rw [start] at h
    exact h
  have image : ∀ᶠ t in 𝓝 (0 : ℝ), x t ∈ Set.range D.chart :=
    (inside.and (near.eventually D.near_image)).mono fun _ h => h.2.mp h.1
  have exists_point (t : ℝ) : ∃ p : Four, x t ∈ Set.range D.chart → D.chart p = x t := by
    by_cases h : x t ∈ Set.range D.chart
    · obtain ⟨p,hp⟩ := h
      exact ⟨p,fun _ => hp⟩
    · exact ⟨1,fun hx => False.elim (h hx)⟩
  let q (t : ℝ) := Classical.choose (exists_point t)
  have e : ∀ᶠ t in 𝓝 (0 : ℝ), D.chart (q t) = x t :=
    image.mono fun t ht => Classical.choose_spec (exists_point t) ht
  have base : q 0 = 1 := by
    apply faithful D.back
    change D.chart (q 0) = D.chart 1
    rw [e.self_of_nhds,start,D.chart_zero]
  refine ⟨q,base,?_⟩
  intro i j
  apply (D.entry_jet d i j).congr_of_eventuallyEq
  refine e.mono ?_
  intro t ht
  change Matrix.diagonal (phase (q t)) i j = D.box (x t) i j
  rw [← ht]
  exact congrArg (fun M : Matrix Pack Pack ℂ => M i j) (D.box_slice (phase (q t))).symm

end BHT4Block.Physical.Frame
