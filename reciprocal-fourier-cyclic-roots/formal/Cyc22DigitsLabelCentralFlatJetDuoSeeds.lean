module

public import Cyc22DigitsLabelCentralFlatJetDuoExit

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → poles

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

/-- Core labels in the pole chart. A simultaneous mirror
will be an additional independent bit of the final code. -/
@[expose] def basisPlate (w : Fin 3) : DuoPlate :=
  match w.val with
  | 0 => core 0 2 8 4 9 poles
  | 1 => core 2 0 8 5 7 poles
  | _ => core 2 0 2 6 8 poles

theorem basis_clean (w : Fin 3) : (basisPlate w).Cleanly := by
  fin_cases w
  · exact core_clean 0 (show Duo 2 8 4 9 poles by constructor <;> decide)
  · exact core_clean 2 (show Duo 0 8 5 7 poles by constructor <;> decide)
  exact core_clean 2 (show Duo 0 2 6 8 poles by constructor <;> decide)

theorem pair_site (x u v : F) :
    x ∈ ({u,v} : Keys) ↔ x^2-(u+v)*x+coeff u v-1 = 0 := by
  rw [show x^2-(u+v)*x+coeff u v-1 = (x-u)*(x-v) by unfold coeff; ring]
  simp only [Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,sub_eq_zero]

theorem pair_set (hs : u+v = h+k) (hc : coeff u v = coeff h k) :
    ({u,v} : Keys) = {h,k} := by
  ext x
  rw [pair_site,pair_site,hs,hc]

/-- Agreement of the pole set, row sets, pair sums and products with a fixed model. -/
abbrev FixedCode (z : Fin 4) (r : F) (X : DuoPlate) :=
  Sites (firstRow z) = Sites X.y ∧ Sites (lastRow z) = Sites X.t ∧
    poles = X.N ∧ (design z).B*r = X.u+X.v ∧ r = X.h+X.k ∧
    (design z).left r = coeff X.u X.v ∧ (design z).right r = coeff X.h X.k

theorem find_code {z : Fin 4} {r : F} (hr : allowed z r) :
    ∃ (w : Fin 3) (d : F), d ≠ 0 ∧ FixedCode z r ((basisPlate w).travel 0 1 0 d) := by
  rcases hr with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl|rfl|rfl⟩
  · exact ⟨0,1,by decide,by decide⟩
  · exact ⟨0,-1,by decide,by decide⟩
  · exact ⟨1,1,by decide,by decide⟩
  · exact ⟨1,-1,by decide,by decide⟩
  · exact ⟨2,1,by decide,by decide⟩
  exact ⟨2,-1,by decide,by decide⟩

theorem cut_covered {z : Fin 4} (m : Duo u v h k poles)
    (he : (core z u v h k poles).Silent) :
    ∃ w : Fin 3, Covered (core z u v h k poles) (basisPlate w) := by
  obtain ⟨hr,hs,ha,hd⟩ := cut m he
  obtain ⟨w,d,hg,hy,ht,hn,h₁,h₂,h₃,h₄⟩ := find_code hr
  exact ⟨w,0,1,0,d,one_ne_zero,hg,hy,ht,pair_set (hs.trans h₁) (ha.trans h₃),
    pair_set h₂ (hd.trans h₄),hn⟩

theorem necessary {p : Masks} (hp : p ∈ sectorMasks q 3) :
    ∃ (b c : Bool) (w : Fin 3) (X : DuoPlate),
      BothWays X (basisPlate w) ∧ X.face b c = p := by
  obtain ⟨b,c,z,u,v,h,k,X,m,he,hx,hm⟩ := pair_original hp
  obtain ⟨w,hw⟩ := cut_covered m he
  exact ⟨b,c,w,X,hx.thenCover hw,hm⟩

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
