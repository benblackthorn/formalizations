module

public import Cyc22DigitsLabelCentralFlatJetDuoFibre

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

variable {r a : F} {P : Keys}

theorem moved_root (r : F) (ha : a ≠ 0) (P : Keys) (x : F) :
    rootOf (changeKeys r a P) (changeKey r a x) = a^P.card*rootOf P x := by
  have h (b : F) : changeKey r a x-changeKey r a b = a*(x-b) := by
    unfold changeKey
    ring
  simp only [rootOf,changeKeys,Finset.prod_image (change_inj r ha).injOn,h,
    Finset.prod_mul_distrib,Finset.prod_const]

theorem pull_quartic (r : F) (ha : a ≠ 0) (hp : P.card = 4) (z : F)
    (hs : N ⊆ quarticLevel (changeKeys r a P) z) :
    N ⊆ changeKeys r a (quarticLevel P (z / a^4)) := by
  intro x hx
  obtain ⟨b,hb⟩ := (changeEquiv r ha).surjective x
  change changeKey r a b = x at hb
  subst x
  obtain ⟨hn,he⟩ := quartic_mem.mp (hs hx)
  rw [moved_root r ha,hp] at he
  rw [change_mem r ha,quartic_mem]
  refine ⟨mt (change_mem r ha).mpr hn,?_⟩
  exact (eq_div_iff (pow_ne_zero 4 ha)).mpr ((mul_comm _ _).trans he)

theorem four_lift (hp : P.card = 4) (hn : N.card = 3)
    (hL : ∃ z, N ⊆ quarticLevel P z) :
    ∃ r a : F, a ≠ 0 ∧ P = changeKeys r a (plainSeed 0) ∧
      N = changeKeys r a {0,4,7} := by
  obtain ⟨i,r,a,ha,hi,rfl⟩ := quartet_exists hp
  obtain ⟨z,hz⟩ := hL
  have he := pull_quartic r ha hi z hz
  have hc := Finset.card_le_card he
  rw [hn,changeKeys,Finset.card_image_of_injective _ (change_inj r ha)] at hc
  obtain ⟨rfl,_,hq⟩ := large_fibre i hi _ hc
  rw [hq] at he
  refine ⟨r,a,ha,rfl,Finset.eq_of_subset_of_card_le he ?_⟩
  rw [hn,changeKeys,Finset.card_image_of_injective _ (change_inj r ha)]; decide

theorem Duo.quartet (m : Duo u v h k N) (hc : N.card = 3)
    (h₀ : singletonMoment N u v h k 0 = 0)
    (h₁ : singletonMoment N u v h k 1 = 0) :
    ∃ r a : F, a ≠ 0 ∧ positiveKeys u v h k N = changeKeys r a (plainSeed 0) ∧
      N = changeKeys r a {0,4,7} := by
  apply four_lift (m.four hc) hc
  obtain ⟨z,hz⟩ := m.level hc h₀ h₁
  exact ⟨z,fun x hx => quartic_mem.mpr
    ⟨fun he => (pos_key.mp he).2.2.2.2 hx,hz x hx⟩⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
