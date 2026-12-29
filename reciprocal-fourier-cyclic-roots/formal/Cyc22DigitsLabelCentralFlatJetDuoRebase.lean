module

public import Cyc22DigitsLabelCentralFlatJetDuoFibreLift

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

/-- Four positive offsets in the translated configuration. -/
abbrev shiftPos : Keys := {3,4,7,8}
/-- Three negative offsets in the translated configuration. -/
abbrev shiftNeg : Keys := {0,5,6}
/-- Four marked offsets in the translated configuration. -/
abbrev shiftMarked : Keys := {1,2,9,10}

theorem move_twice (r a b : F) (P : Keys) :
    changeKeys r a (changeKeys 0 b P) = changeKeys r (a*b) P := by
  rw [changeKeys,changeKeys,changeKeys,Finset.image_image]
  have he : changeKey r a ∘ changeKey 0 b = changeKey r (a*b) := by
    funext x
    simp [changeKey,mul_assoc]
  rw [he]

theorem duo_marked (m : Duo u v h k N) :
    {u,v,h,k} = (positiveKeys u v h k N ∪ N)ᶜ := by
  ext x
  rw [Finset.mem_compl,Finset.mem_union,pos_key]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro hx (hp|hn)
    · exact hx.elim hp.1 (fun e => e.elim hp.2.1
        (fun f => f.elim hp.2.2.1 hp.2.2.2.1))
    obtain ⟨a,b,c,d⟩ := m.distinct hn
    exact hx.elim a (fun e => e.elim b (fun f => f.elim c d))
  · intro hx
    by_contra hn
    simp only [not_or] at hn
    exact hx (.inl ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,fun z => hx (.inr z)⟩)

theorem move_remainder (r : F) {a : F} (ha : a ≠ 0) :
    (changeKeys r a shiftPos ∪ changeKeys r a shiftNeg)ᶜ =
      changeKeys r a shiftMarked := by
  have he : (shiftPos ∪ shiftNeg)ᶜ = shiftMarked := by decide
  ext x
  obtain ⟨b,hb⟩ := (changeEquiv r ha).surjective x
  change changeKey r a b = x at hb
  subst x
  rw [Finset.mem_compl,Finset.mem_union,change_mem r ha,change_mem r ha,
    change_mem r ha,← he,Finset.mem_compl,Finset.mem_union]

theorem Duo.delay_shape (m : Duo u v h k N) (hc : N.card = 3)
    (h₀ : singletonMoment N u v h k 0 = 0)
    (h₁ : singletonMoment N u v h k 1 = 0) :
    ∃ r a : F, a ≠ 0 ∧ N = changeKeys r a shiftNeg ∧
      ({u,v,h,k} : Keys) = changeKeys r a shiftMarked := by
  obtain ⟨r,a,ha,hp,hn⟩ := m.quartet hc h₀ h₁
  have hpa : plainSeed 0 = changeKeys 0 3 shiftPos := by decide
  have hna : ({0,4,7} : Keys) = changeKeys 0 3 shiftNeg := by decide
  rw [hpa,move_twice] at hp
  rw [hna,move_twice] at hn
  have hd := mul_ne_zero ha (by decide : (3 : F) ≠ 0)
  refine ⟨r,a*3,hd,hn,?_⟩
  rw [duo_marked m,hp,hn,move_remainder r hd]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
