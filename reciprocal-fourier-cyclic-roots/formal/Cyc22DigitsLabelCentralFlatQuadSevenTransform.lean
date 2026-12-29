module

public import Cyc22DigitsLabelCentralFlatQuadSevenDoubleLink

import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

/-- A literal indexing of the four points, without a quotient. -/
abbrev Indexed (y : Row F) (Y : Keys) := Finset.univ.image y = Y

/-- The positive block; the dual block uses the opposite label. -/
abbrev waveRow (q : C22ProjectiveRoot) (y : Row F) (s : F) : Row ℂ :=
  fun i => capWave q (s*y i)

/-- Wave row evaluated at the negated argument. -/
abbrev backRow (q : C22ProjectiveRoot) (t : Row F) (s : F) := waveRow q t (-s)

/-- The negative sign is used exactly on the common omitted-positive
and selected-negative keys, never on a parity complement. -/
abbrev stripe (D J : Keys) (s : F) : ℂ :=
  if s ∈ Low.nodes D J then -1 else 1

variable {Y T D J : Keys} {y t : Row F} {A B : Signal} {q : C22ProjectiveRoot}

theorem Indexed.has (hl : Indexed y Y) (i : Fin 4) : y i ∈ Y := by
  rw [← hl]
  exact Finset.mem_image_of_mem y (Finset.mem_univ _)

theorem Indexed.inj (hl : Indexed y Y) (hy : Y.card = 4) :
    Set.InjOn y (↑(Finset.univ : Finset (Fin 4))) := by
  apply Finset.card_image_iff.mp
  rw [hl,hy,Finset.card_univ,Fintype.card_fin]

theorem read_wave (q : C22ProjectiveRoot) (hl : Indexed y Y) (hy : Y.card = 4)
    (hb : Within Y B) (r : F) :
    read (B ∘ y) (waveRow q y r) = ft q B r := by
  rw [ft_wave]
  have hsub : (∑ i ∈ Y, B i * capWave q (r*i)) = ∑ i, B i * capWave q (r*i) := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro v _ hv
    rw [show B v = 0 from not_ne_iff.mp fun h => hv (hb v h),zero_mul]
  rw [← hsub,← hl,Finset.sum_image (hl.inj hy)]
  unfold read
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact mul_comm _ _

theorem ft_active (f : Frame Y T D J) (w : ChannelsAt q Tᶜ Y Dᶜ J A B) :
    ∃ v, ft q B v ≠ 0 := by
  by_contra h
  have hb : B = 0 := by
    refine prime_cut (q:=q) (C:=Finset.univ) w.right ?_ ?_
    · exact fun i _ => not_ne_iff.mp fun hi => h ⟨i,hi⟩
    rw [Finset.card_univ,ZMod.card,f.y]
    decide
  apply w.nontrivial
  refine ⟨prime_cut (q:=q) (C:=Dᶜ ∪ J) w.left ?_ ?_,hb⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · simpa [hb] using w.plus v hv
    simpa [hb] using w.minus v hv
  have he : Dᶜ ∩ J = J \ D := by
    ext v
    simp only [Finset.mem_inter,Finset.mem_compl,Finset.mem_sdiff,and_comm]
  have ec := Finset.card_union_add_card_inter Dᶜ J
  rw [he,Finset.card_compl,ZMod.card,f.d,f.j] at ec
  rw [Finset.card_compl,ZMod.card,f.t]
  have hh := f.hi
  omega

theorem stripe_outside (w : ChannelsAt q Tᶜ Y Dᶜ J A B) {r : F} (hr : r ∉ D \ J) :
    ft q A r + stripe D J r * ft q B r = 0 := by
  by_cases hd : r ∈ D
  · have hj : r ∈ J := not_not.mp fun h => hr (Finset.mem_sdiff.mpr ⟨hd,h⟩)
    have hn : r ∈ Low.nodes D J := Finset.mem_inter.mpr ⟨hd,hj⟩
    rw [stripe,ite_eq_left hn,neg_one_mul,← sub_eq_add_neg]
    have hm := w.minus r hj
    rw [ft_wave] at hm
    rw [ft_wave,ft_wave,← Finset.sum_sub_distrib]
    simpa only [Pi.sub_apply,sub_mul] using hm
  have hn : r ∉ Low.nodes D J := fun h => hd (Finset.mem_inter.mp h).1
  rw [stripe,ite_eq_right hn,one_mul]
  have hp := w.plus r (Finset.mem_compl.mpr hd)
  rw [ft_wave] at hp
  rw [ft_wave,ft_wave,← Finset.sum_add_distrib]
  simpa only [Pi.add_apply,add_mul] using hp

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
