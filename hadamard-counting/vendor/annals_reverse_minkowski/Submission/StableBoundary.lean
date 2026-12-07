-- Modified for the Hadamard counting supplement to share the rank proof.
-- Modified for the Hadamard counting supplement. Use the shared discreteness lemma for sublattices.
-- Modified for the Hadamard counting supplement. Remove the separate containment premise from
-- `det_quotLattice_of_det_one` and `stable_quotLattice_of_det_one`. Primitivity supplies containment.
-- Modified for the Hadamard counting supplement to resolve Lean build warnings.
-- Redundant public imports removed for the Hadamard counting supplement.
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.Boundary
public import Submission.Transport
public import Submission.SubLattice
public import Submission.MainStable

@[expose] public section

open Module Real
open scoped Real BigOperators InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

/-!
# Gaussian mass bounds from a primitive sublattice

For a full-rank host lattice of rank `m`, the first bound uses a primitive stable sublattice
of rank `0 < r < m` and its stable orthogonal quotient of rank `m − r`. Mass bounds for the
factors at `1/t r` and `1/t (m − r)` give host Voronoi mass at least `2/3` at `1/t m`.
The second bound derives stability of both factors from stability of the host and a primitive
determinant-one sublattice of rank `0 < r < m`.
-/

noncomputable section
namespace Submission.StableBoundary

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- `ℒ'` is orthogonal to its quotient: `ℒ' ⊆ realSpan ℒ'` and
`quotLattice ℒ (realSpan ℒ') ⊆ (realSpan ℒ')ᗮ`. -/
lemma orthogonalPair_quotLattice (ℒ ℒ' : Submodule ℤ E) :
    Submission.QuotientLattice.OrthogonalPair ℒ'
      (Submission.QuotientLattice.quotLattice ℒ (Submission.QuotientLattice.realSpan ℒ')) := by
  intro x hx y hy
  have hxS : x ∈ (Submission.QuotientLattice.realSpan ℒ' : Submodule ℝ E) := by
    exact Submodule.subset_span hx
  have hyperp : y ∈ ((Submission.QuotientLattice.realSpan ℒ')ᗮ : Submodule ℝ E) := by
    have hle := Submission.QuotientLattice.quotLattice_le_orthogonal ℒ
      (Submission.QuotientLattice.realSpan ℒ')
    -- hle : quotLattice ℒ (realSpan ℒ') ≤ (realSpan ℒ')ᗮ.restrictScalars ℤ
    exact hle hy
  exact (Submodule.mem_orthogonal (Submission.QuotientLattice.realSpan ℒ') y).mp hyperp x hxS

/-- The real span of the quotient is the whole orthogonal complement (the quotient is
full-rank there): containment `⊆` from `quotLattice_le_orthogonal`, equality of dimensions
from the rank hypothesis `hfinQ`. -/
lemma realSpan_quotLattice_eq_orthogonal (ℒ ℒ' : Submodule ℤ E)
    [DiscreteTopology ℒ'] [DiscreteTopology (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ'))]
    (hfinQ : Module.finrank ℤ (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ')) = m - Module.finrank ℤ ℒ') :
    Submission.QuotientLattice.realSpan (Submission.QuotientLattice.quotLattice ℒ
        (Submission.QuotientLattice.realSpan ℒ')) = (Submission.QuotientLattice.realSpan ℒ')ᗮ := by
  classical
  let Q : Submodule ℤ E := Submission.QuotientLattice.quotLattice ℒ
    (Submission.QuotientLattice.realSpan ℒ')
  let S : Submodule ℝ E := Submission.QuotientLattice.realSpan ℒ'
  have hRQ_le : Submission.QuotientLattice.realSpan Q ≤ Sᗮ := by
    dsimp [S]
    apply Submodule.span_le.mpr
    intro x hx
    have hle := Submission.QuotientLattice.quotLattice_le_orthogonal ℒ
      (Submission.QuotientLattice.realSpan ℒ')
    simpa [Q] using hle hx
  have hdimU : Module.finrank ℝ (Submission.QuotientLattice.realSpan Q) = Module.finrank ℤ Q := by
    exact Commons.Lattice.Discrete.finrank_span_eq_finrank _ Q
  have hdimV : Module.finrank ℝ (Sᗮ) = m - Module.finrank ℤ ℒ' := by
    have hadd := S.finrank_add_finrank_orthogonal
    have hE : Module.finrank ℝ E = m := by simp
    have hdimS : Module.finrank ℝ S = Module.finrank ℤ ℒ' := by
      dsimp [S]
      exact Commons.Lattice.Discrete.finrank_span_eq_finrank _ ℒ'
    rw [hE, hdimS] at hadd
    omega
  have hfinQ' : Module.finrank ℤ Q = m - Module.finrank ℤ ℒ' := by
    dsimp [Q]
    exact hfinQ
  have hdims : Module.finrank ℝ (Submission.QuotientLattice.realSpan Q) =
      Module.finrank ℝ (Sᗮ) := by
    rw [hdimU, hdimV, hfinQ']
  have hR : Submission.QuotientLattice.realSpan Q = Sᗮ := by
    exact Submodule.eq_of_le_of_finrank_eq hRQ_le hdims
  simpa [Q, S, Submission.QuotientLattice.realSpan] using hR



/-- The ambient is spanned by the real spans of the two orthogonal factors: for every
point `x`, its orthogonal decomposition `w + (x−w)` has both parts in
`span ℝ (ℒ' ⊔ Q)` (from `hR`, the complement part is in `realSpan Q`). -/
lemma isZLattice_sup_quotLattice (ℒ ℒ' : Submodule ℤ E)
    (hΛd : DiscreteTopology ((ℒ' ⊔ (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ'))) : Submodule ℤ E))
    (hR : Submission.QuotientLattice.realSpan (Submission.QuotientLattice.quotLattice ℒ
        (Submission.QuotientLattice.realSpan ℒ')) = (Submission.QuotientLattice.realSpan ℒ')ᗮ) :
    IsZLattice ℝ (ℒ' ⊔ (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ'))) := by
  classical
  haveI : DiscreteTopology ((ℒ' ⊔ (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ'))) : Submodule ℤ E) := hΛd
  constructor
  let Q : Submodule ℤ E := Submission.QuotientLattice.quotLattice ℒ
    (Submission.QuotientLattice.realSpan ℒ')
  let S : Submodule ℝ E := Submission.QuotientLattice.realSpan ℒ'
  let Λ : Submodule ℤ E := ℒ' ⊔ Q
  -- span ℝ ((ℒ' ⊔ Q) : Set E) = ⊤: every point is the sum of an S-part and an
  -- (Sᗮ = realSpan Q)-part, both inside the span of the sup.
  apply le_antisymm
  · exact le_top
  · intro x hx
    rcases (inferInstance : S.HasOrthogonalProjection).exists_orthogonal x with ⟨w, hwS, hwper⟩
    have hspan1 : (w : E) ∈ Submodule.span ℝ ((Λ : Submodule ℤ E) : Set E) := by
      have hle1 : S ≤ Submodule.span ℝ ((Λ : Submodule ℤ E) : Set E) := by
        dsimp [S]
        exact Submodule.span_mono (SetLike.coe_subset_coe.mpr (le_sup_left : ℒ' ≤ ℒ' ⊔ Q))
      exact hle1 hwS
    have hspan2 : (x - w) ∈ Submodule.span ℝ ((Λ : Submodule ℤ E) : Set E) := by
      have hv : x - w ∈ Sᗮ := hwper
      have hvQ : x - w ∈ Submission.QuotientLattice.realSpan Q := by
        dsimp [Q, S] at hv ⊢
        rw [hR]
        exact hv
      have hle2 : Submission.QuotientLattice.realSpan Q ≤
          Submodule.span ℝ ((Λ : Submodule ℤ E) : Set E) := by
        dsimp [S, Q, Λ]
        exact Submodule.span_mono (SetLike.coe_subset_coe.mpr (le_sup_right : Q ≤ ℒ' ⊔ Q))
      exact hle2 hvQ
    have hxmem : x ∈ Submodule.span ℝ ((Λ : Submodule ℤ E) : Set E) := by
      have h : w + (x - w) = x := by abel
      rw [← h]
      exact Submodule.add_mem _ hspan1 hspan2
    simpa [Λ, Q, Submission.QuotientLattice.realSpan] using hxmem

/-- Let the full-rank host `ℒ` have a primitive stable sublattice `ℒ'` of rank `0 < r < m`.
Assume the orthogonal quotient `Q` is discrete and stable of rank `m − r`, and `ℒ' ⊔ Q`
is discrete. The lower-rank mass hypotheses give mass at least `2/3` for the Voronoi cell
of `ℒ` at `1/t m`. -/
theorem boundary_gamma_of_stable_pair (m : ℕ) (hm : 2 ≤ m)
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology ℒ]
    (hfinL : Module.finrank ℤ ℒ = m)
    (ℒ' : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology ℒ']
    (hr1L' : 1 ≤ Module.finrank ℤ ℒ') (hrmL' : Module.finrank ℤ ℒ' < m)
    (hStL' : Submission.StableLattices.Stable ℒ')
    (hQd : DiscreteTopology ((Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ')) : Submodule ℤ (EuclideanSpace ℝ (Fin m))))
    (hfinQ : Module.finrank ℤ (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ')) = m - Module.finrank ℤ ℒ')
    (hStQ : Submission.StableLattices.Stable (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ')))
    (hp : Submission.QuotientLattice.Primitive ℒ' ℒ)
    (hΛd : DiscreteTopology ((ℒ' ⊔ (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ'))) : Submodule ℤ (EuclideanSpace ℝ (Fin m))))
    (ih : ∀ (r : ℕ), r < m → ∀ (ℒd : Submodule ℤ (EuclideanSpace ℝ (Fin r)))
      [DiscreteTopology ℒd], Submission.StableLattices.Stable ℒd →
      Module.finrank ℤ ℒd = r →
      (2 : ℝ) / 3 ≤ Submission.GaussianMeasure.gammaMass (1 / Submission.MainStable.t r)
        (Submission.Voronoi.voronoi ℒd)) :
    (2 : ℝ) / 3 ≤ Submission.GaussianMeasure.gammaMass (1 / Submission.MainStable.t m)
      (Submission.Voronoi.voronoi ℒ) := by
  classical
  have hℒ : IsZLattice ℝ ℒ := Submission.MainStable.isZLattice_of_finrank (n := m) ℒ hfinL
  haveI : DiscreteTopology (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ')) := hQd
  haveI : DiscreteTopology (Submission.Transport.transLattice ℒ') :=
    Submission.Transport.transLattice_discrete ℒ'
  haveI : DiscreteTopology (Submission.Transport.transLattice
      (Submission.QuotientLattice.quotLattice ℒ (Submission.QuotientLattice.realSpan ℒ'))) :=
    Submission.Transport.transLattice_discrete (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ'))
  have hop : Submission.QuotientLattice.OrthogonalPair ℒ' (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ')) :=
    orthogonalPair_quotLattice (m := m) ℒ ℒ'
  have hR : Submission.QuotientLattice.realSpan (Submission.QuotientLattice.quotLattice ℒ
        (Submission.QuotientLattice.realSpan ℒ')) = (Submission.QuotientLattice.realSpan ℒ')ᗮ :=
    realSpan_quotLattice_eq_orthogonal (m := m) ℒ ℒ' hfinQ
  have hΛz : IsZLattice ℝ (ℒ' ⊔ (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ'))) :=
    isZLattice_sup_quotLattice (m := m) ℒ ℒ' hΛd hR
  have hrmQ : Module.finrank ℤ (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ')) < m := by
    rw [hfinQ]
    omega
  have ihL' : (2 : ℝ) / 3 ≤ Submission.GaussianMeasure.gammaMass
      (1 / Submission.MainStable.t (Module.finrank ℤ ℒ'))
      (Submission.Voronoi.voronoi (Submission.Transport.transLattice ℒ')) := by
    exact ih (Module.finrank ℤ ℒ') hrmL' (Submission.Transport.transLattice ℒ')
      (Submission.Transport.stable_of_stable_transported ℒ' hStL')
      (Submission.Transport.finrank_transLattice ℒ')
  have ihQ : (2 : ℝ) / 3 ≤ Submission.GaussianMeasure.gammaMass
      (1 / Submission.MainStable.t (Module.finrank ℤ
        (Submission.QuotientLattice.quotLattice ℒ (Submission.QuotientLattice.realSpan ℒ'))))
      (Submission.Voronoi.voronoi (Submission.Transport.transLattice
        (Submission.QuotientLattice.quotLattice ℒ (Submission.QuotientLattice.realSpan ℒ')))) := by
    exact ih (Module.finrank ℤ (Submission.QuotientLattice.quotLattice ℒ
        (Submission.QuotientLattice.realSpan ℒ'))) hrmQ
      (Submission.Transport.transLattice (Submission.QuotientLattice.quotLattice ℒ
        (Submission.QuotientLattice.realSpan ℒ')))
      (Submission.Transport.stable_of_stable_transported
        (Submission.QuotientLattice.quotLattice ℒ (Submission.QuotientLattice.realSpan ℒ'))
        hStQ)
      (Submission.Transport.finrank_transLattice (Submission.QuotientLattice.quotLattice ℒ
        (Submission.QuotientLattice.realSpan ℒ')))
  exact Submission.Boundary.boundary_gamma_bound (m := m) (hm := hm) (ℒ := ℒ)
    (hfinL := hfinL) (ℒ' := ℒ') (hr1L' := hr1L') (hrmL' := hrmL') (hStL' := hStL')
    (hQd := hQd) (hfinQ := hfinQ) (hStQ := hStQ) (hp := hp) (hΛd := hΛd)
    (hΛz := hΛz) (hop := hop) (hR := hR) (ihL' := ihL') (ihQ := ihQ)


/-!
## Primitive determinant-one sublattices

A primitive determinant-one sublattice of positive rank strictly
below the host rank gives the boundary case of the stable-lattice
argument. This section proves that the sublattice and its quotient
are stable and applies the smaller-rank mass bounds.
-/

/-- det-one quotient from det-one primitive sublattice of a stable host. -/
lemma det_quotLattice_of_det_one (ℒ' ℒ : Submodule ℤ E) [DiscreteTopology ℒ] [DiscreteTopology ℒ']
    (hSt : Submission.StableLattices.Stable ℒ)
    (hp : Submission.QuotientLattice.Primitive ℒ' ℒ)
    (hdetL' : ReverseMinkowski.determinant ℒ' = 1)
    [DiscreteTopology (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ'))] :
    ReverseMinkowski.determinant (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ')) = 1 := by
  classical
  rw [Submission.SubLattice.determinant_quot_generic (nA := m) (ℒ' := ℒ') (ℒ := ℒ)
    (Submission.QuotientLattice.realSpan ℒ') rfl hp]
  rw [Submission.StableLattices.det_eq_one_of_stable hSt, hdetL']
  norm_num

/-- The quotient of a stable host by a det-one primitive sublattice is stable. -/
lemma stable_quotLattice_of_det_one (ℒ' ℒ : Submodule ℤ E) [DiscreteTopology ℒ] [DiscreteTopology ℒ']
    (hSt : Submission.StableLattices.Stable ℒ)
    (hp : Submission.QuotientLattice.Primitive ℒ' ℒ)
    (hdetL' : ReverseMinkowski.determinant ℒ' = 1)
    [DiscreteTopology (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ'))] :
    Submission.StableLattices.Stable (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ')) := by
  classical
  constructor
  · exact det_quotLattice_of_det_one ℒ' ℒ hSt hp hdetL'
  · intro N₀ hN₀le hdTN₀
    haveI : DiscreteTopology N₀ := hdTN₀
    let M : Submodule ℤ E := Submission.Filtration.interLattice ℒ (Submission.QuotientLattice.realSpan ℒ') N₀
    have hMle : M ≤ ℒ := by
      dsimp [M]
      exact Submission.Filtration.interLattice_le ℒ (Submission.QuotientLattice.realSpan ℒ') N₀
    haveI : DiscreteTopology M := by
      dsimp [M]
      exact Commons.Lattice.Discrete.discreteTopology_of_le (ℒ := ℒ)
        (ℒ' := Submission.Filtration.interLattice ℒ (Submission.QuotientLattice.realSpan ℒ') N₀)
        (Submission.Filtration.interLattice_le ℒ (Submission.QuotientLattice.realSpan ℒ') N₀)
    have hdetMge : 1 ≤ ReverseMinkowski.determinant M := by
      exact (Submission.StableLattices.all_subdet_ge_one_of_stable hSt) M hMle
    have hdetM : ReverseMinkowski.determinant M =
        ReverseMinkowski.determinant ℒ' * ReverseMinkowski.determinant N₀ := by
      dsimp [M]
      exact Submission.Filtration.det_intermediate_mul (ℒ' := ℒ') (ℒ := ℒ)
        (Submission.QuotientLattice.realSpan ℒ') rfl hp (M' := N₀) hN₀le
    have hN₀eq : ReverseMinkowski.determinant N₀ = ReverseMinkowski.determinant M := by
      rw [hdetM, hdetL']
      ring
    rw [hN₀eq]
    exact hdetMge

/-- In a stable full-rank lattice, a primitive determinant-one sublattice of
rank in `[1,m)` and its orthogonal quotient are both stable. The lower-rank
bounds then give the host lattice's Voronoi mass lower bound. -/
theorem boundary_gamma_of_primitive_det_one (hm : 2 ≤ m)
    (ℒ : Submodule ℤ E) [DiscreteTopology ℒ]
    (hStL : Submission.StableLattices.Stable ℒ) (hfinL : Module.finrank ℤ ℒ = m)
    (ℒ' : Submodule ℤ E) [DiscreteTopology ℒ']
    (hle : ℒ' ≤ ℒ) (hp : Submission.QuotientLattice.Primitive ℒ' ℒ)
    (hdetL' : ReverseMinkowski.determinant ℒ' = 1)
    (hr1L' : 1 ≤ Module.finrank ℤ ℒ') (hrmL' : Module.finrank ℤ ℒ' < m)
    (ih : ∀ (r : ℕ), r < m → ∀ (ℒd : Submodule ℤ (EuclideanSpace ℝ (Fin r)))
      [DiscreteTopology ℒd], Submission.StableLattices.Stable ℒd →
      Module.finrank ℤ ℒd = r →
      (2 : ℝ) / 3 ≤ Submission.GaussianMeasure.gammaMass (1 / Submission.MainStable.t r)
        (Submission.Voronoi.voronoi ℒd)) :
    (2 : ℝ) / 3 ≤ Submission.GaussianMeasure.gammaMass (1 / Submission.MainStable.t m)
      (Submission.Voronoi.voronoi ℒ) := by
  classical
  have hQd : DiscreteTopology (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ')) :=
    Submission.QuotientLattice.discrete_quotLattice (ℒ' := ℒ') (ℒ := ℒ)
      (Submission.QuotientLattice.realSpan ℒ') rfl hp
  haveI : DiscreteTopology (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ')) := hQd
  have hStL' : Submission.StableLattices.Stable ℒ' :=
    Submission.StableLattices.stable_of_det_one_le hStL hle hdetL'
  have hdetQ : ReverseMinkowski.determinant (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ')) = 1 :=
    det_quotLattice_of_det_one ℒ' ℒ hStL hp hdetL'
  have hStQ : Submission.StableLattices.Stable (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ')) :=
    stable_quotLattice_of_det_one ℒ' ℒ hStL hp hdetL'
  have hfinQ : Module.finrank ℤ (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ')) = m - Module.finrank ℤ ℒ' := by
    have hf : Module.finrank ℤ (Submission.QuotientLattice.quotLattice ℒ
        (Submission.QuotientLattice.realSpan ℒ')) =
        Module.finrank ℤ ℒ - Module.finrank ℤ ℒ' :=
      Submission.Filtration.finrank_quotLattice (ℒ' := ℒ') (ℒ := ℒ)
        (Submission.QuotientLattice.realSpan ℒ') rfl hp
    rwa [hfinL] at hf
  have hop : Submission.QuotientLattice.OrthogonalPair ℒ'
      (Submission.QuotientLattice.quotLattice ℒ (Submission.QuotientLattice.realSpan ℒ')) :=
    orthogonalPair_quotLattice ℒ ℒ'
  have hΛd : DiscreteTopology ((ℒ' ⊔ (Submission.QuotientLattice.quotLattice ℒ
      (Submission.QuotientLattice.realSpan ℒ'))) : Submodule ℤ E) := by
    change DiscreteTopology (Submission.QuotientLattice.supMod ℒ'
      (Submission.QuotientLattice.quotLattice ℒ (Submission.QuotientLattice.realSpan ℒ')))
    exact Submission.QuotientLattice.discrete_supMod hop
  exact boundary_gamma_of_stable_pair (m := m) (hm := hm) (ℒ := ℒ)
    (hfinL := hfinL) (ℒ' := ℒ') (hr1L' := hr1L') (hrmL' := hrmL') (hStL' := hStL')
    (hQd := hQd) (hfinQ := hfinQ) (hStQ := hStQ) (hp := hp) (hΛd := hΛd) (ih := ih)

end Submission.StableBoundary
