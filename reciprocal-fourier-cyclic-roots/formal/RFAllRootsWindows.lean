module

public import RFCompactFinite
public import RFSVBasisLengths
import RFSVBasisConservation
import Mathlib.Topology.Separation.Hausdorff

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.AllRoots

open Module Filter Topology Compactness
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {ι : Type*} [Fintype ι] (F H : ι → MvPolynomial ι ℂ)

/-- This is a condition on positions only, with no rank or length clause. -/
abbrev Captures : Prop :=
  ∀ U : Set (ι → ℂ), IsOpen U → solutions F ⊆ U →
    ∀ᶠ ε : ℂ in 𝓝[≠] 0, solutions (fixedRows F H ε) ⊆ U

/-- Nearby roots in the region with combined length equal to the original local length. -/
abbrev Parcel (G : ι → MvPolynomial ι ℂ) (B : Set (ι → ℂ))
    (p : solutions F) (Z : Finset (ι → ℂ)) : Prop :=
  (∀ q, q ∈ Z ↔ q ∈ B ∧ q ∈ solutions G) ∧
    (∑ q ∈ Z, FreeBasis.pointLength G q) = FreeBasis.pointLength F p.val

/-- Pick the small windows before asking for a uniform range in the parameter. -/
theorem windows [Module.Finite ℂ (CoordRing F)] :
    ∃ B : solutions F → Set (ι → ℂ),
      (∀ p, IsOpen (B p) ∧ p.val ∈ B p) ∧
      Pairwise (fun p q => Disjoint (B p) (B q)) ∧
      ∀ p, ∀ᶠ ε : ℂ in 𝓝 0, ∃ Z, Parcel F (fixedRows F H ε) (B p) p Z := by
  classical
  obtain ⟨O, ho, hd⟩ := (support_finite F).t2_separation
  have hi (p : solutions F) (q : ι → ℂ) (hq : q ∈ O p.val)
      (hz : ∀ i, MvPolynomial.eval q (F i) = 0) : q = p.val := by
    by_contra h
    exact Set.disjoint_left.mp (hd hz p.property h) (ho q).1 hq
  choose B hb hp hs hnear using fun p : solutions F =>
    FreeBasis.local_conservation F H p.val (O p.val) (ho p.val).2
      (ho p.val).1 p.property (hi p)
  refine ⟨B, fun p => ⟨hb p, hp p⟩, ?_, ?_⟩
  · intro p q hpq
    exact Disjoint.mono (hs p) (hs q)
      (hd p.property q.property fun h => hpq (Subtype.ext h))
  · intro p
    refine (hnear p).mono ?_
    rintro ε ⟨Z, hZ, _, hl⟩
    exact ⟨Z, hZ, hl⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.AllRoots
