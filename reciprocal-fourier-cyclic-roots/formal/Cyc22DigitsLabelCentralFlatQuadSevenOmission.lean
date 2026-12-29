module

public import Cyc22DigitsLabelCentralFlatQuadSevenErasures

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

open Low

variable {Y T D J : Keys} {q : C22ProjectiveRoot}

/-- What remains of a five-set after deleting the *same* chosen
node on both sides; the supplementary sets are D∖J and J∖D. -/
theorem residual {X Z N : Keys} {v : F} (e : N = X ∩ Z) (h : v ∈ N) (g : F → F) :
    (∑ x ∈ X \ Z, g x) + (∑ x ∈ N.erase v, g x) = (∑ x ∈ X, g x) - g v := by
  have hu : (X \ Z) ∪ N = X := by
    ext x
    simp only [e,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hd : Disjoint (X \ Z) N := by
    apply Finset.disjoint_left.mpr
    intro x hx hn
    rw [e] at hn
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hn).2
  have hs : (∑ x ∈ (X \ Z) ∪ N, g x) = (∑ x ∈ X \ Z, g x) + ∑ x ∈ N, g x :=
    Finset.sum_union hd
  rw [hu,← Finset.add_sum_erase _ g h] at hs
  rw [hs]
  ring

/-- Moment tests computed after removing the selected residue. -/
abbrev omitted (Y T D J : Keys) (i : Fin 3) (v : F) :=
  tests Y T (Low.total J-v) (Low.total D-v)
    (Low.second J-v^2) (Low.second D-v^2) i

theorem bracket_retain (Y T D J : Keys) (i : Fin 3) :
    bracket D J (omitted Y T D J i) =
      ∑ v ∈ nodes D J, weight (fixed D J) ((nodes D J).erase v) *
        ticket Y T D J i (Low.total ((nodes D J).erase v)) (Low.second ((nodes D J).erase v)) := by
  apply Finset.sum_congr rfl
  intro v hv
  have d : nodes D J = D ∩ J := rfl
  have j : nodes D J = J ∩ D := Finset.inter_comm _ _
  simp only [ticket,omitted,Low.total,Low.second,residual j hv (fun x => x),
    residual d hv (fun x => x),residual j hv (fun x => x^2),residual d hv (fun x => x^2)]

theorem bracket_vanish (f : Frame Y T D J) (w : Singular q Y T D J) (i : Fin 3) :
    bracket D J (omitted Y T D J i) = 0 := by
  rw [bracket_retain]
  obtain ⟨_,_,hc⟩ := frame_sizes f
  rcases (Low.key_sizes f).1 with hn | hn
  · rw [← omit_one (fixed D J) hn (ticket Y T D J i)]
    exact single_project f w (by omega) i
  refine (mul_eq_zero.mp ?_).resolve_left (by decide : (-2:F) ≠ 0)
  rw [← omit_two (fixed D J) hn (ticket Y T D J i)]
  exact double_project f w (by omega) i

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
