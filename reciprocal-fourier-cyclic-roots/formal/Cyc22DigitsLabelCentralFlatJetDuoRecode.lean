module

public import Cyc22PaleySixFieldCommon
public import Cyc22DigitsLabelCentralFlatJetDuoRowChoice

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

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → poles
/-- Configuration with the two label triples specified by the model index. -/
abbrev core (z : Fin 4) (u v h k : F) (N : Keys) : DuoPlate :=
  ⟨firstRow z,lastRow z,u,v,h,k,N⟩

theorem pole_cover (hc : N.card = 2) : ∃ r d : F, d ≠ 0 ∧ N = changeKeys r d poles := by
  obtain ⟨x,z,hxz,rfl⟩ := Finset.card_eq_two.mp hc
  have ht : (2 : F) ≠ 0 := by decide
  let r := (x+z)/2
  let d := (x-z)/2
  have hp : changeKey r d 1 = x := by
    apply mul_left_cancel₀ ht
    rw [changeKey,mul_one,mul_add]
    unfold r d
    rw [mul_comm (2 : F) ((x+z)/2),mul_comm (2 : F) ((x-z)/2),
      div_mul_cancel₀ _ ht,div_mul_cancel₀ _ ht]
    ring
  have hm : changeKey r d (-1) = z := by
    apply mul_left_cancel₀ ht
    rw [changeKey,mul_neg_one,← sub_eq_add_neg,mul_sub]
    unfold r d
    rw [mul_comm (2 : F) ((x+z)/2),mul_comm (2 : F) ((x-z)/2),
      div_mul_cancel₀ _ ht,div_mul_cancel₀ _ ht]
    ring
  exact ⟨r,d,div_ne_zero (sub_ne_zero.mpr hxz) ht,by simp [changeKeys,poles,hp,hm]⟩

variable {r d : F} {z : Fin 4}

theorem reverse_duo (hd : d ≠ 0)
    (m : Duo (changeKey r d u) (changeKey r d v) (changeKey r d h) (changeKey r d k)
      (changeKeys r d N)) : Duo u v h k N := by
  have hc : (changeKeys r d N).card = N.card :=
    Finset.card_image_of_injective _ (change_inj r hd)
  exact ⟨mt (congrArg (changeKey r d)) m.uv,mt (congrArg (changeKey r d)) m.hk,
    mt (congrArg (changeKey r d)) m.uh,mt (congrArg (changeKey r d)) m.uk,
    mt (congrArg (changeKey r d)) m.vh,mt (congrArg (changeKey r d)) m.vk,
    mt (change_mem r hd).mpr m.un,mt (change_mem r hd).mpr m.vn,
    mt (change_mem r hd).mpr m.hn,mt (change_mem r hd).mpr m.kn,hc ▸ m.low,hc ▸ m.high⟩

theorem core_clean (z : Fin 4) (m : Duo u v h k N) : (core z u v h k N).Cleanly :=
  ⟨(pair_rows z).1,(pair_rows z).2.1,m⟩

theorem cover_core (q : C22ProjectiveRoot) (hx : X.Cleanly) (he : X.Silent)
    (hd : d ≠ 0) (hn : X.N = changeKeys r d N)
    (hr : Aligned X.y X.t (firstRow z) (lastRow z)) :
    ∃ u v h k, Duo u v h k N ∧ (core z u v h k N).Silent ∧
      Covered X (core z u v h k N) := by
  have sur : Function.Surjective (changeKey r d) := (changeEquiv r hd).surjective
  obtain ⟨U,hU⟩ := sur X.u
  obtain ⟨V,hV⟩ := sur X.v
  obtain ⟨H,hH⟩ := sur X.h
  obtain ⟨K,hK⟩ := sur X.k
  have hm := hx.2.2
  rw [← hU,← hV,← hH,← hK,hn] at hm
  have m := reverse_duo hd hm
  obtain ⟨s,a,ha,hy,ht⟩ := hr
  have hc : Covered X (core z U V H K N) :=
    ⟨s,a,r,d,ha,hd,hy,ht,by simp only [marks,hU,hV],
      by simp only [gaps,hH,hK],hn⟩
  exact ⟨U,V,H,K,m,(hc.quiet q hx (core_clean z m)).mp he,hc⟩

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
