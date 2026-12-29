module

public import Cyc22PaleyEightNoSpareFixLayer
public import Cyc22PaleyEightNoSpareSingle

public section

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

variable {q : C22ProjectiveRoot} {U V : Shore} {A B G H : Signal}

/-- All solutions on this same ordered matrix are proportional.
The argument uses the missing-row pivot and the exact signed
subtraction, not an assumption about the dimension of a kernel. -/
theorem full_line (p : (U,V) ∈ positiveSites q 8 9) (w : On q U V A B)
    (v : On q U V G H) :
    ∃ r : ℂ, r ≠ 0 ∧ (∀ i, A i = r*G i) ∧ (∀ i, B i = r*H i) := by
  have z : ∃ r : ℂ, r ≠ 0 ∧ diffAt r A G = 0 ∧ diffAt r B H = 0 := by
    rcases pivot_exists p with ⟨i,_,a⟩ | ⟨i,_,b⟩
    · let r := A i / G i
      have k := a _ _ v
      refine ⟨r,div_ne_zero (a _ _ w) k,?_⟩
      by_contra m
      apply a _ _ (diff_channels w v r m)
      dsimp only [diffAt,r]
      rw [div_mul_cancel₀ _ k,sub_self]
    let r := B i / H i
    have k := b _ _ v
    refine ⟨r,div_ne_zero (b _ _ w) k,?_⟩
    by_contra m
    apply b _ _ (diff_channels w v r m)
    dsimp only [diffAt,r]
    rw [div_mul_cancel₀ _ k,sub_self]
  obtain ⟨r,hr,ha,hb⟩ := z
  refine ⟨r,hr,?_,?_⟩
  · exact fun i => sub_eq_zero.mp (congrFun ha i)
  exact fun i => sub_eq_zero.mp (congrFun hb i)

theorem any_solution (p : (U,V) ∈ positiveSites q 8 9) (v : On q U V G H) :
    (U,V) ∉ deleted ↔ Sharp q V G H := by
  rw [exact_signs p]
  refine ⟨fun h => h G H v,?_⟩
  intro s A B w
  obtain ⟨r,hr,ha,hb⟩ := full_line p w v
  exact sharp_transfer hr ha hb s

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
