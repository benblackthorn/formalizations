module

public import Cyc22DigitsLabelCentralFlatJetProduct
public import Cyc22DigitsLabelCentralFlatJetWaveInk

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Weighted vector difference using the two cancelling coefficients. -/
abbrev cancelFirst (k l : ℂ) (x y : Vec ℂ) : Vec ℂ := fun j => k*y j-l*x j

theorem cancel_act {x y b : Vec ℂ} {k l τ : ℂ} (hx : act x b = k*τ)
    (hy : act y b = l*τ) : act (cancelFirst k l x y) b = 0 := by
  calc
    _ = k*act y b - l*act x b := by unfold cancelFirst act; ring
    _ = 0 := by rw [hx,hy]; ring

theorem border_zero {a h x y z b : Vec ℂ} {τ : ℂ} (hb : b ≠ 0) (hn : h 0 ≠ 0)
    (ha : act a b = 0) (hx : act x b = h 0*τ) (hy : act y b = h 1*τ)
    (hz : act z b = h 2*τ) : border a h x y z = 0 := by
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  calc
    _ = br a (cancelFirst (h 0) (h 1) x y) (cancelFirst (h 0) (h 2) x z) := by
      unfold border br cancelFirst
      ring
    _ = 0 := three_zero hb ha (cancel_act hx hy) (cancel_act hx hz)

/-- Complex lift of the integer sign assigned by the key set. -/
abbrev dye (N : Keys) (a : F) := (ink N a : ℂ)
/-- Weights sampled at the three labelled positions. -/
abbrev weightsAt (B : Signal) (y : Labels) : Vec ℂ := fun i => B (y i)

theorem dye_tint (N : Keys) (M : Signal) (a : F) : dye N a * M a = tint N M a := by
  by_cases h : a ∈ N <;> simp [dye,ink,tint,h]

variable {q : C22ProjectiveRoot} {A B : Signal} {y t : Labels} {X C D : Keys}

theorem minority_ne (w : ChannelsAt q X (Sites y) C D A B) (h : X.card = 8)
    (hv : 8 ≤ (C ∪ D).card) (hy : Clean y) : weightsAt B y ≠ 0 := by
  intro he
  have hb : B = 0 := by
    funext r
    change B r = 0
    by_contra hr
    have hs := w.right r hr
    simp only [Sites,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl
    · exact hr (congrFun he 0)
    · exact hr (congrFun he 1)
    · exact hr (congrFun he 2)
  apply w.nontrivial
  exact zero_if_one_slice w.left w.right w.plus w.minus
    (by rw [h,three_keys hy]; exact hv) (.inr hb)

theorem triple_ft (q : C22ProjectiveRoot) (hy : Clean y) (hw : Within (Sites y) B) (a : F) :
    act (wave q y a) (weightsAt B y) = ft q B a := by
  calc
    _ = ∑ i ∈ Sites y, B i * capWave q (a*i) := by
      rw [three_sum hy]
      unfold act wave weightsAt
      ring
    _ = _ := by
      rw [ft_wave]
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro i _ hi
      have he : B i = 0 := not_ne_iff.mp (fun e => hi (hw i e))
      rw [he,zero_mul]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
