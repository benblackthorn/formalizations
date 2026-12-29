module

public import RFLocalRows

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Tangent vector formed from the given basis coefficients. -/
noncomputable abbrev tangent (y : ι → ℂ) : P.T := ∑ k, y k • b k

theorem tangent_apply (y : ι → ℂ) (L : Module.Dual ℂ E) :
    L (tangent P b y) = turn P b y L := by
  change (L.domRestrict P.T) (∑ k, y k • b k) = ∑ k, L (b k) • y k
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, LinearMap.domRestrict_apply, smul_eq_mul, smul_eq_mul, mul_comm]

theorem tangent_injective : Function.Injective (tangent P b) := by
  classical
  have h (y : ι → ℂ) (k : ι) : b.coord k (tangent P b y) = y k := by
    rw [tangent, map_sum]
    simp [map_smul, Module.Basis.coord_apply, Finsupp.single_apply]
  intro x y he
  funext k
  rw [← h x k, he, h]

theorem coords_zero (x : ι → S)
    (hx : ∀ i ∈ D.R, turn P b x (D.row i) = 0) : x = 0 := by
  funext k
  change x k = 0
  by_contra hn
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hn
  let y := fun j => φ (x j)
  have h (i : I) (hi : i ∈ D.R) : D.row i (tangent P b y) = 0 := by
    rw [tangent_apply]
    have he := congrArg φ (hx i hi)
    simpa only [turn, map_sum, map_smul, map_zero, y] using he
  have he : tangent P b y = tangent P b 0 := by
    have hz : tangent P b 0 = 0 := by simp [tangent]
    rw [hz]
    apply Subtype.ext
    change (tangent P b y : E) = 0
    exact P.separate _ _ ((P.tangent_gauge _).trans (map_zero _).symm)
      fun i hi => (h i hi).trans (map_zero _).symm
  have hz : φ (x k) = 0 := congrFun (tangent_injective P b he) k
  exact one_ne_zero (hφ.symm.trans hz)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
