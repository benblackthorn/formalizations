module

public import Cyc22DigitsLabelCentralFlatJetDuoReduce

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

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

theorem Duo.distinct (m : Duo u v h k N) {x : F} (hx : x ∈ N) :
    x ≠ u ∧ x ≠ v ∧ x ≠ h ∧ x ≠ k :=
  ⟨fun e => m.un (e ▸ hx),fun e => m.vn (e ▸ hx),
    fun e => m.hn (e ▸ hx),fun e => m.kn (e ▸ hx)⟩

theorem Duo.weight (m : Duo u v h k N) {x : F} (hx : x ∈ N) :
    fourRoot u v h k x ≠ 0 := by
  obtain ⟨a,b,c,d⟩ := m.distinct hx
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr a) (sub_ne_zero.mpr b)) (sub_ne_zero.mpr c))
    (sub_ne_zero.mpr d)

theorem two_first (m : Duo u v h k N) (hc : N.card = 2)
    (he : singletonMoment N u v h k 0 = 0) : singletonMoment N u v h k 1 ≠ 0 := by
  intro hz
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
  have ha := m.weight (Finset.mem_insert_self a ({b} : Keys))
  simp only [singletonMoment,Finset.sum_pair hab,pow_zero,pow_one,mul_one] at he hz
  apply mul_ne_zero ha (sub_ne_zero.mpr hab)
  calc
    _ = (fourRoot u v h k a*a+fourRoot u v h k b*b)-
      (fourRoot u v h k a+fourRoot u v h k b)*b := by ring
    _ = _ := by rw [hz,he,zero_mul,sub_self]

theorem duo_mean (hy : Clean y) (ht : Clean t) (m : Duo u v h k N)
    (hc : N.card = 2) (w : DuoAt q y t u v h k N A B) : mean t = mean y := by
  have he := duo_tests hy ht (integral_duo hy ht m w)
  obtain ⟨h₀,h₁⟩ := lead_moment m he
  exact sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right (two_first m hc h₀))

theorem duo_ordinary (m : Duo u v h k N) (q : C22ProjectiveRoot)
    (hn : singletonMoment N u v h k 1 ≠ 0) : ColumnJets q u v h k N := by
  refine ⟨0,?_⟩
  intro y t A B hy ht w
  have he := duo_tests hy ht (integral_duo hy ht m w)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (lead_moment m he).2).resolve_right hn)

theorem duo_inert (m : Duo u v h k N) (q : C22ProjectiveRoot)
    (hn : singletonMoment N u v h k 0 ≠ 0) : ColumnJets q u v h k N := by
  refine ⟨0,?_⟩
  intro y t A B hy ht w
  have he := duo_tests hy ht (integral_duo hy ht m w)
  exact False.elim (hn (lead_moment m he).1)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
