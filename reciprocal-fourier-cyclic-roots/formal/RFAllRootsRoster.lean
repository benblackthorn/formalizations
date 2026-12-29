module

public import RFAllRootsWindows
import RFFibreProduct
import RFLossCost
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.AllRoots

open Module Filter Topology Compactness
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {ι : Type*} [Fintype ι] (F H : ι → MvPolynomial ι ℂ)

/-- Add all windows without discarding the multiplicity of any point. -/
theorem roster [Module.Finite ℂ (CoordRing F)] [Fintype (solutions F)]
    (G : ι → MvPolynomial ι ℂ) (B : solutions F → Set (ι → ℂ))
    (hd : Pairwise fun p q => Disjoint (B p) (B q))
    (he : solutions G ⊆ ⋃ p, B p) (Z : solutions F → Finset (ι → ℂ))
    (hZ : ∀ p, Parcel F G (B p) p (Z p)) :
    Module.Finite ℂ (CoordRing G) ∧ finrank ℂ (CoordRing G) = finrank ℂ (CoordRing F) := by
  classical
  have hz : Set.PairwiseDisjoint (↑(Finset.univ : Finset (solutions F))) Z := by
    intro p _ q _ h
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact Set.disjoint_left.mp (hd h) (((hZ p).1 v).mp hv).1 (((hZ q).1 v).mp hv').1
  let Y := Finset.univ.biUnion Z
  have hy (v : ι → ℂ) : v ∈ Y ↔ v ∈ solutions G := by
    unfold Y
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨p, _, hv⟩
      exact (((hZ p).1 v).mp hv).2
    · intro hv
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (he hv)
      exact ⟨p, Finset.mem_univ _, ((hZ p).1 v).mpr ⟨hp, hv⟩⟩
  have hu : solutions G = (↑Y : Set (ι → ℂ)) := Set.ext fun v => (hy v).symm
  have hk : IsCompact (solutions G) := hu.symm ▸ Y.finite_toSet.isCompact
  let : Module.Finite ℂ (CoordRing G) := (compact_affine G hk).1
  refine ⟨inferInstance, (Fibre.total_length G Y hy).2.trans ?_⟩
  unfold Y
  rw [Finset.sum_biUnion hz]
  refine Eq.trans ?_ (Loss.sum_point_lengths F)
  exact Finset.sum_congr rfl fun p _ => (hZ p).2

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.AllRoots
