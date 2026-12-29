module

public import Cyc22DigitsLabelCentralFlatQuadSevenTransform
public import Cyc22DigitsLabelCentralFlatQuadCodes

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

variable {Y T D J : Keys} {y t : Row F} {A B : Signal} {q : C22ProjectiveRoot}

theorem omitted_block (ht : Indexed t T) (ha : Within Tᶜ A) :
    (∑ v, ft q A v • backRow q t v) = 0 := by
  funext i
  have hz : A (t i) = 0 :=
    not_ne_iff.mp fun h => Finset.mem_compl.mp (ha _ h) (ht.has i)
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,backRow,waveRow,neg_mul,Pi.zero_apply]
  change synth q (ft q A) (t i) = 0
  rw [synth_ft,hz,mul_zero]

theorem dual_block (ht : Indexed t T) (w : ChannelsAt q Tᶜ Y Dᶜ J A B)
    (a b c : Row ℂ) (hh : ∀ s ∈ D \ J, blade a b c (backRow q t s) = 0) :
    (∑ s, (stripe D J s * ft q B s) * blade a b c (backRow q t s)) = 0 := by
  let u (s : F) := ft q A s + stripe D J s * ft q B s
  have he :
      (∑ s, (stripe D J s * ft q B s) • backRow q t s) =
      (∑ s, u s • backRow q t s) := by
    dsimp only [u]
    simp only [add_smul,Finset.sum_add_distrib,omitted_block (q:=q) ht w.left,zero_add]
  have hd := congrArg (blade a b c) he
  simp only [blade_sum,blade_smul] at hd
  rw [hd]
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : s ∈ D \ J
  · rw [hh s hs,mul_zero]
  rw [show u s = 0 from stripe_outside w hs,zero_mul]

/-- Actual physical channels give the exterior relations on the same
projective root, not merely a pair of determinant ranks. -/
theorem channel_link (f : Frame Y T D J) (w : ChannelsAt q Tᶜ Y Dᶜ J A B)
    (hy : Indexed y Y) (ht : Indexed t T) :
    Link (stripe D J) (waveRow q y) (backRow q t) (J \ D) (D \ J) (B ∘ y) := by
  obtain ⟨z,hz⟩ := ft_active f w
  have law := read_wave q hy f.y w.right
  refine ⟨?_,⟨z,?_⟩,?_,?_⟩
  · intro h0
    apply hz
    rw [← law z,h0]
    simp [read]
  · rw [law]
    exact hz
  · intro v hv
    rw [law]
    exact Low.double_zero w v hv
  intro a b c h
  simp only [law]
  exact dual_block ht w a b c h

/-- Convert the existing ordered quartet to the four physical keys. -/
abbrev slots (y : Quartet) : Row F :=
  ![y.1,y.2 0,y.2 1,y.2 2]

theorem slots_cover (y : Quartet) : Indexed (slots y) (positions y) := by
  change (Finset.univ.image (slots y)) = {y.1,y.2 0,y.2 1,y.2 2}
  ext x
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    exact .inr (.inr (.inr rfl))
  rintro (rfl | rfl | rfl | rfl)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  exact ⟨3,rfl⟩

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
