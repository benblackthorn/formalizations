module

public import Cyc22EraseSplitKernel7
public import Cyc22PaleyEightNoSpareFourMarked

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic renaming H → cut3

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming undo_cube → un_cube

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FourCut

open FiveCut

/-- Monic quartic with negative sum as its cubic coefficient. -/
abbrev cut4 (s b c d t : F) := t^4-s*t^3+b*t^2+c*t+d

/-- Read a monic quartic through its four exact field labels. -/
abbrev FourRoots (T : Keys) (s b c d : F) :=
  ∀ t : F, t ∈ T ↔ cut4 s b c d t = 0

theorem factorize {T : Keys} (h : T.card = 4) :
    ∃ b c d : F, FourRoots T (tot T) b c d := by
  obtain ⟨y,hy,rfl⟩ := quartet h
  let a := y.1
  let b := y.2 0
  let c := y.2 1
  let d := y.2 2
  have e : tot (positions y) = a+b+c+d := by
    rw [tot,CentralFold.QuadJets.Seven.Low.total,positions,Finset.sum_insert hy.1,three_sum hy.2]
    dsimp only [a,b,c,d]
    ring
  refine ⟨a*b+a*c+a*d+b*c+b*d+c*d,-(a*b*c+a*b*d+a*c*d+b*c*d),a*b*c*d,?_⟩
  intro t
  rw [e,cut4,show t^4-(a+b+c+d)*t^3+(a*b+a*c+a*d+b*c+b*d+c*d)*t^2+
      -(a*b*c+a*b*d+a*c*d+b*c*d)*t+a*b*c*d = (t-a)*(t-b)*(t-c)*(t-d) by ring]
  simp only [positions,Sites,a,b,c,d,Finset.mem_insert,Finset.mem_singleton,
    mul_eq_zero,sub_eq_zero,or_assoc]

/-- Sum of the pairwise products of the three row entries. -/
abbrev middle (m : CentralFold.TripleJets.Labels) := m 0*m 1+m 0*m 2+m 1*m 2
/-- Negated product of the three row entries. -/
abbrev base (m : CentralFold.TripleJets.Labels) := -(m 0*m 1*m 2)

theorem cubic_factor {m : CentralFold.TripleJets.Labels} (h : center3 m = 0) (x : F) :
    cut3 (middle m) (base m) x = (x-m 0)*(x-m 1)*(x-m 2) := by
  unfold cut3 middle base
  unfold center3 at h
  linear_combination x^2*h

theorem cubic_exact {m : CentralFold.TripleJets.Labels} (h : center3 m = 0) (x : F) :
    x ∈ Sites m ↔ cut3 (middle m) (base m) x = 0 := by
  rw [cubic_factor h]
  simp only [Sites,Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,sub_eq_zero,
    or_assoc]

theorem weighted_factor {m : CentralFold.TripleJets.Labels} (h : center3 m = 0) (x : F) :
    weight m x = FiveCut.factor m * cut3 (middle m) (base m) x := by
  rw [product_weight,cubic_factor h]
  ring

theorem three_not_pure {m : CentralFold.TripleJets.Labels} (h : center3 m = 0) (hm : Clean m) :
    middle m ≠ 0 := by
  intro z
  have s := (cubic_exact h _).mp (in_sites m 0)
  have t := (cubic_exact h _).mp (in_sites m 1)
  rw [cut3,z,zero_mul,add_zero] at s t
  have u : (m 0)^3 = (m 1)^3 := by linear_combination s - t
  exact hm.1 (by rw [← un_cube (m 0),u,un_cube])

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
