module

public import Cyc22PaleyBandSixUpperRadiusColumns
public import Cyc22PaleyBandSixUpperOppositeCut
public import Cyc22PaleyBandSixUpperOpenPair

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Reduce

theorem normalized :
    Three (X (-3) 1) (4+0) (0+5) ∧ Three (Y (-3) 1) (4-0) (0-5) := by
  obtain ⟨hp,hn,_⟩ := row_sizes (-3) one_ne_zero
  refine ⟨⟨hp,?_⟩,⟨hn,?_⟩⟩
  · intro x hx
    have e : (x-1)*(x-2)*(x+3) = 0 := by
      simp only [X,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> ring
    calc
      _ = (x-1)*(x-2)*(x+3)+11*(x-1) := by ring
      _ = 0 := by rw [e,show (11:F)=0 by decide]; ring
  · intro x hx
    have e : (x+1)*(x+2)*(x-3) = 0 := by
      simp only [Y,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> ring
    calc
      _ = (x+1)*(x+2)*(x-3)+11*(x+1) := by ring
      _ = 0 := by rw [e,show (11:F)=0 by decide]; ring

theorem mean_pair (u v : F) : ∃ A C : F, A+C = u ∧ A-C = v := by
  refine ⟨6*(u+v),6*(u-v),?_,?_⟩
  · calc
      _ = (6*2:F)*u := by ring
      _ = u := by rw [show (6*2:F)=1 by decide,one_mul]
  · calc
      _ = (6*2:F)*v := by ring
      _ = v := by rw [show (6*2:F)=1 by decide,one_mul]

/-- Exactly the row and ordered column restrictions needed for the
three occupancy tests. This states necessity only. -/
theorem alternatives {M P N : Keys} {m a b c : F} {f g : Tape}
    (hm : M.card = 4) (hp : Cubic.tripleAt 0 P) (hn : Cubic.tripleAt 0 N)
    (hd : P ≠ N) (x : Quartic M m a b c) (t : FourLaw P N m a b c f g) :
    Quartic M 0 1 0 9 ∨
    (Quartic M 0 a 0 c ∧ (∃ i, P = fourTriple 0 i) ∧ ∃ j, N = fourTriple 0 j) ∨
    ((∀ v ∈ M, v*(v^2-1)*(v^2-9) = 0) ∧
      ∃ l : F, l ≠ 0 ∧ P = X (-3*l) l ∧ N = Y (-3*l) l) := by
  obtain ⟨u,w,p⟩ := coefficients hp
  obtain ⟨v,z,n⟩ := coefficients hn
  obtain ⟨A,C,h₁,h₂⟩ := mean_pair u v
  obtain ⟨B,D,h₃,h₄⟩ := mean_pair w z
  rw [← h₁,← h₃] at p
  rw [← h₂,← h₄] at n
  by_cases hc : C = 0
  · rw [hc,add_zero] at p
    rw [hc,sub_zero] at n
    obtain ⟨l,hl,hp',hn'⟩ := opposite_pair p n hd
    rw [hp',hn'] at t
    have y := scale_opposite hl t
    exact .inr (.inr ⟨opposite_cut hm x normalized.1 normalized.2 y,l,hl,hp',hn'⟩)
  by_cases he : D = 0
  · exact .inr (.inl (zero_product p n x hd hc he t))
  exact .inl (open_pair p n hm x hc he t)

end Reduce

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
