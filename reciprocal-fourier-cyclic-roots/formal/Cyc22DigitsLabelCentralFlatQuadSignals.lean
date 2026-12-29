module

public import Cyc22DigitsLabelCentralFlatQuadCodes
public import Cyc22DigitsLabelCentralFlatJetDrive
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

/-- The first entry is the distinguished physical site, not
a free intercept. The three remaining sites retain their order. -/
abbrev total4 (z : Four ℂ) := z.1 + act ones z.2
/-- Four-site Fourier wave split into a distinguished entry and a triple. -/
abbrev wave4 (q : C22ProjectiveRoot) (y : Quartet) (z : Four ℂ) (v : F) :=
  capWave q (v*y.1)*z.1 + act (wave q y.2 v) z.2
/-- Four-site Fourier wave shifted by the chosen frequency. -/
abbrev train4 (q : C22ProjectiveRoot) (h : F) (y : Quartet) (z : Four ℂ) : Signal :=
  fun r => wave4 q y z (r-h)
/-- Signal sampled and modulated at each of the four sites. -/
abbrev placed4 (q : C22ProjectiveRoot) (h : F) (y : Quartet) (B : Signal) : Four ℂ :=
  (capWave q (h*y.1)*B y.1,placed q h y.2 B)
/-- Signed row action using the distinguished entry and the three remaining sites. -/
abbrev row4 (y : Quartet) (z : Four ℂ) (x : F) :=
  sign (y.1-x)*z.1 + act (point y.2 x) z.2
/-- Scaled signed action minus the total of the four coefficients. -/
abbrev residual4 (q : C22ProjectiveRoot) (a : F) (y : Quartet) (z : Four ℂ) (x : F) :=
  scale q a * row4 y z x - total4 z

theorem train_center4 (q : C22ProjectiveRoot) (h : F) (y : Quartet) (z : Four ℂ) :
    train4 q h y z h = total4 z := by
  simp only [train4,wave4,total4,act,wave,ones,sub_self,zero_mul,capWave_zero,one_mul]

theorem placed4_train (q : C22ProjectiveRoot) (h : F) (hy : Separated y)
    (hw : Within (positions y) B) : train4 q h y (placed4 q h y B) = ft q B := by
  funext r
  have hp (x : F) : capWave q ((r-h)*x)*(capWave q (h*x)*B x) =
      B x*capWave q (r*x) := by
    rw [← mul_assoc,← capWave_add,show (r-h)*x+h*x = r*x by ring,mul_comm]
  calc
    _ = ∑ i ∈ positions y, B i*capWave q (r*i) := by
      rw [positions,Finset.sum_insert hy.1,three_sum hy.2]
      simp only [train4,wave4,placed,act,wave,hp,add_assoc]
    _ = _ := by
      rw [ft_wave]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [show B i = 0 from not_ne_iff.mp fun e => hi (hw i e),zero_mul]

theorem placed4_nonzero (ht : T.card = 4) (hy : Separated y)
    (w : ChannelsAt q Tᶜ (positions y) (palette h d)ᶜ (palette h d) A B) :
    placed4 q h y B ≠ 0 := by
  intro he
  have hb : B = 0 := by
    funext x
    change B x = 0
    by_contra hn
    apply mul_ne_zero (capWave_ne q (h*x)) hn
    rcases Finset.mem_insert.mp (w.right x hn) with h₀|hk
    · rw [h₀]
      exact congrArg Prod.fst he
    have hh := congrArg Prod.snd he
    simp only [Sites,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · exact congrFun hh 0
    · exact congrFun hh 1
    exact congrFun hh 2
  apply w.nontrivial
  exact zero_if_one_slice w.left w.right w.plus w.minus (by
    rw [Finset.card_compl,ZMod.card,ht,four_sites hy,(palette_sound h d).full,
      Finset.card_univ,ZMod.card]; decide) (.inr hb)

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
