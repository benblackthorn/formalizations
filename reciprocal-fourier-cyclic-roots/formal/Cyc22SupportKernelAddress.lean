module

import Cyc22LiveMove
public import Cyc22EraseFlagsAddress
public import Cyc22HistoricalMinorReadback
import Cyc22LiteralResidualEulerReindex
import Mathlib.Data.Finset.Sum

public section

open Cyc22.LengthInterface.Boundary renaming freq_mem → in_freqZeros

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
namespace C22Incidence.SupportReadback

open Legendre.Kary.Signed.Laurent.FourierNewton
open Cyc22.LengthInterface (G coeff wave subFourier freqZeros ExactSupport Lines)
open Cyc22.LengthInterface.Erasure.Moving (fwd reflected wave_inverse wave_reverse wave_read)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
  (K readWave dim read_rank twice)

noncomputable section

/-- The time support is retained. It is the missing, negated frequency set
that becomes the Fourier zero labels, not the support V itself. -/
@[expose] def marks (A V : Finset G) : Finset FourierTag22 :=
  A.disjSum (freqZeros V)

open Cyc22.LengthInterface.Boundary renaming frequency_reverse → swapped_twice

/-- The ambient bijection is defined before filtering by any rank. -/
@[expose] def address : (Finset G × Finset G) ≃ Finset FourierTag22 :=
  let e : Finset G ≃ Finset G :=
    ⟨freqZeros, freqZeros, swapped_twice, swapped_twice⟩
  (Equiv.prodCongr (Equiv.refl (Finset G)) e).trans
    (Finset.sumEquiv (α := G) (β := G)).toEquiv.symm

theorem address_apply (A V : Finset G) : address (A,V) = marks A V := rfl

private theorem forward_mem (q : C22ProjectiveRoot) (A V : Finset G)
    (z : ↥(K q.val A V)) :
    fwd q.val z.val ∈ K q.val (freqZeros V) Aᶜ := by
  constructor
  · intro i h
    exact z.property.2 i (by simpa only [Finset.mem_compl,not_not] using h)
  · intro j h
    exact (twice q.property z.val j).mpr (z.property.1 (-j) ((in_freqZeros V j).mp h))

private theorem inverse_mem (q : C22ProjectiveRoot) (A V : Finset G)
    (z : ↥(K q.val (freqZeros V) Aᶜ)) :
    reflected q.val z.val ∈ K q.val A V := by
  constructor
  · intro i h
    have e : -i ∈ freqZeros V := by rw [in_freqZeros,neg_neg]; exact h
    rw [reflected,z.property.2 (-i) e,zero_div]
  · intro j h
    rw [wave_inverse q.property]
    exact z.property.1 j (by simpa only [Finset.mem_compl,not_not] using h)

/-- Fourier inversion identifies the two kernels on the original ordered
coordinates. No complement-rank identity is an input. -/
def kernel (q : C22ProjectiveRoot) (A V : Finset G) :
    K q.val A V ≃ₗ[ℂ] K q.val (freqZeros V) Aᶜ where
  toFun z := ⟨_,forward_mem q A V z⟩
  invFun z := ⟨_,inverse_mem q A V z⟩
  left_inv z := Subtype.ext (wave_reverse q.property z.val)
  right_inv z := Subtype.ext (wave_inverse q.property z.val)
  map_add' u v := by
    apply Subtype.ext
    funext i
    exact map_add (readWave q.val i) u.val v.val
  map_smul' a v := by
    apply Subtype.ext
    funext i
    exact map_smul (readWave q.val i) a v.val

theorem rank_plus_nullity (q : C22ProjectiveRoot) (A V : Finset G) :
    (c22PhysicalProjectiveDecone q).centralRank (marks A V) + dim q.val A V = 22 := by
  let I : Finset (Fin 22) := A
  let J : Finset (Fin 22) := freqZeros V
  have eq : (Finset.univ : Finset (Fin 22)) \ I = (Aᶜ : Finset G) := by
    exact (Finset.compl_eq_univ_sdiff A).symm
  have hr := c22CentralRank_selectedTaggedLabels q I J
  rw [c22SelectedTaggedLabels_eq_disjSum,HistoricalWeight.same_rank,eq] at hr
  have rank : (c22PhysicalProjectiveDecone q).centralRank (marks A V) =
      A.card + (subFourier q.val (freqZeros V) Aᶜ).rank := hr
  have hk : dim q.val A V = dim q.val (freqZeros V) Aᶜ :=
    (kernel q A V).finrank_eq
  rw [rank,hk,Nat.add_assoc,read_rank,Finset.card_add_card_compl,ZMod.card]

theorem rank_readback (q : C22ProjectiveRoot) (A V : Finset G)
    (cv : V.card = 11) :
    (c22PhysicalProjectiveDecone q).centralRank (marks A V) = 21 ↔
      (subFourier q.val A V).rank = 10 := by
  have h := rank_plus_nullity q A V
  have k := read_rank q.val A V
  omega

end

end C22Incidence.SupportReadback
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
