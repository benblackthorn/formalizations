module

public import Cyc22DigitsLabelCentralFlatJetDuoBalance

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming rootProduct → rootOf

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

variable {a b c : F} {f g : F → F}

theorem pair_value (ha : a ∉ ({b,c} : Keys)) (hb : b ≠ c) (hp : N = {a,b,c})
    (hn : f a ≠ 0) (he : PairZero N f)
    (hg : PairZero N (fun x => f x*g x)) : g a = g b := by
  have hc : a ≠ c := fun e => ha (by rw [e]; simp)
  obtain ⟨h₀,h₁⟩ := pair_zero f ha hb hp he
  obtain ⟨h₂,h₃⟩ := pair_zero (fun x => f x*g x) ha hb hp hg
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_ne_zero hn (sub_ne_zero.mpr hc))
  calc
    _ = f a*g a*a+f b*g b*b+f c*g c*c-c*(f a*g a+f b*g b+f c*g c)-
        g b*((f a*a+f b*b+f c*c)-c*(f a+f b+f c)) := by ring
    _ = _ := by rw [h₀,h₁,h₂,h₃]; ring

/-- The one-dimensional kernel argument on three actual
labels. Neither a field derivative nor an inverse is used. -/
theorem pair_level (hc : N.card = 3) (hf : ∀ x ∈ N, f x ≠ 0)
    (he : PairZero N f) (hg : PairZero N (fun x => f x*g x)) :
    ∃ r, ∀ x ∈ N, g x = r := by
  obtain ⟨a,b,c,h₁,h₂,h₃,hN⟩ := Finset.card_eq_three.mp hc
  have hn := hf a (by rw [hN]; simp)
  have hb := pair_value (by simp [h₁,h₂]) h₃ hN hn he hg
  have hp : N = {a,c,b} := by rw [hN,Finset.pair_comm b c]
  have hc' := pair_value (by simp [h₁,h₂]) h₃.symm hp hn he hg
  refine ⟨g a,fun x hx => ?_⟩
  simp only [hN,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · rfl
  · exact hb.symm
  exact hc'.symm

theorem Duo.level (m : Duo u v h k N) (hc : N.card = 3)
    (h₀ : singletonMoment N u v h k 0 = 0)
    (h₁ : singletonMoment N u v h k 1 = 0) :
    ∃ r, ∀ x ∈ N, rootOf (positiveKeys u v h k N) x = r := by
  have he : PairZero N (fourRoot u v h k) := by
    simpa only [PairZero,singletonMoment,pow_zero,pow_one,mul_one] using And.intro h₀ h₁
  exact pair_level hc (fun _ hx => m.weight hx) he (quartic_zero m hc)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
