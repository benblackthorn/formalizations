module

public import Cyc22DigitsLabelCentralFlatQuadSevenMoments
public import Cyc22IntegralDecoder

/-! The common residue is counted twice, not once, in the centered coordinate. -/

public section

open
  Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.QuadJets.Seven.Low
  renaming total_univ → field_total
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement renaming c22OrbitSite_ext → crt_ext

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open AdjFold.EvenCenter

export CentralFold.QuadJets.Seven.Low (total)

theorem cuts_total (W : Shore) (b : ZMod 2) :
    total (cuts W b) = ∑ i ∈ slice W b, c22OrbitResidue i := by
  rw [total, cuts, occupied, Finset.sum_image]
  intro i hi j hj hr
  exact crt_ext hr (((mem_slice _ _ _).mp hi).2.trans ((mem_slice _ _ _).mp hj).2.symm)

theorem cuts_centered {W : Shore} (hm : mass W % 11 = 0) :
    total (cuts W 0) + total (cuts W 1) = 0 := by
  have hd : Disjoint (slice W 0) (slice W 1) := by
    apply Finset.disjoint_left.mpr
    intro i he ho
    have h := ((mem_slice _ _ _).mp he).2.symm.trans ((mem_slice _ _ _).mp ho).2
    exact zero_ne_one h
  have hu : slice W 0 ∪ slice W 1 = W := by
    apply Finset.ext
    intro i
    simp only [Finset.mem_union, mem_slice]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hi
      exact (bit_cases (c22OrbitParity i)).imp (And.intro hi) (And.intro hi)
  have hc : (mass W : F) = 0 := by
    apply val_injective
    change (mass W : F).val = 0
    rw [ZMod.val_natCast, hm]
  rw [cuts_total, cuts_total, ← Finset.sum_union hd, hu]
  simpa only [mass, Nat.cast_sum, c22OrbitResidue] using hc

theorem Holes.total_missing {W : Shore} {z : F} (h : Holes W z) :
    total (occupied W) + 2 * z = 0 := by
  have he : (occupied W)ᶜ = {z + 1, z - 1} := by
    apply Finset.ext
    intro x
    rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, h x]
  have hn : z + 1 ∉ ({z - 1} : Keys) := by
    rw [Finset.mem_singleton]
    intro e
    have ht : (2 : F) = 0 := by linear_combination e
    exact (by decide : (2 : F) ≠ 0) ht
  have hd : Disjoint (occupied W) ((occupied W)ᶜ) := by
    apply Finset.disjoint_left.mpr
    exact fun _ hs hc => (Finset.mem_compl.mp hc) hs
  have hu : occupied W ∪ (occupied W)ᶜ = Finset.univ := by
    apply Finset.ext
    intro x
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
    exact em _
  have hc : total (occupied W) + total ((occupied W)ᶜ) = 0 := by
    rw [total, total, ← Finset.sum_union hd, hu]
    exact field_total
  rw [he, total, total, Finset.sum_insert hn, Finset.sum_singleton] at hc
  rw [total]
  linear_combination hc

theorem counted_double {W : Shore} {d z : F} (hm : mass W % 11 = 0)
    (h : Holes W z) (he : cuts W 0 ∩ cuts W 1 = {d}) : d = -2 * (z - d) := by
  have ht : total (cuts W 0 ∪ cuts W 1) + total (cuts W 0 ∩ cuts W 1) =
      total (cuts W 0) + total (cuts W 1) :=
    Finset.sum_union_inter
  rw [cuts_centered hm, cuts_union, he,
    show total ({d} : Keys) = d by simp [total]] at ht
  linear_combination h.total_missing - ht

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
