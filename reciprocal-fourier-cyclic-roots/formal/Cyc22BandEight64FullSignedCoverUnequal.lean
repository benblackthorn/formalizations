module

public import Cyc22BandEight64NoHoleRowMount
public import Cyc22BandEight64FullSignedColumns

public section

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

local notation "F₁₁" => ZMod 11

private def pick (i j : Fin 30) : Fin 37 × F₁₁ :=
  match i.val with
  | 1 => if j.val = 22 then (0,1) else (0,1)
  | 3 => if j.val = 21 then (1,1) else (0,1)
  | 4 => if j.val = 4 then (2,1) else (0,1)
  | 5 => if j.val = 10 then (5,1) else
      if j.val = 12 then (3,1) else
      if j.val = 22 then (4,1) else (0,1)
  | 6 => if j.val = 4 then (7,1) else
      if j.val = 18 then (6,1) else (0,1)
  | 9 => if j.val = 1 then (9,1) else
      if j.val = 9 then (8,1) else (0,1)
  | 10 => if j.val = 15 then (11,1) else
      if j.val = 17 then (10,1) else (0,1)
  | 11 => if j.val = 14 then (12,1) else (0,1)
  | 12 => if j.val = 0 then (13,1) else
      if j.val = 24 then (14,1) else (0,1)
  | 14 => if j.val = 1 then (15,1) else (0,1)
  | 15 => if j.val = 29 then (16,1) else (0,1)
  | 17 => if j.val = 12 then (17,1) else (0,1)
  | 18 => if j.val = 10 then (19,1) else
      if j.val = 11 then (18,1) else (0,1)
  | 19 => if j.val = 26 then (20,1) else (0,1)
  | 21 => if j.val = 8 then (21,1) else (0,1)
  | 22 => if j.val = 0 then (23,1) else
      if j.val = 6 then (22,1) else
      if j.val = 26 then (24,1) else (0,1)
  | 24 => if j.val = 29 then (25,1) else (0,1)
  | 25 => if j.val = 23 then (26,1) else (0,1)
  | 26 => if j.val = 19 then (27,1) else
      if j.val = 22 then (28,1) else (0,1)
  | 29 => if j.val = 0 then (30,1) else
      if j.val = 14 then (29,1) else (0,1)
  | _ => (0,1)

private def pass (i j : Fin 30) : Prop :=
  (evenCoeffs i).2 - (oddCoeffs j).2 - (evenCoeffs i).1 -
      ((evenCoeffs i).1 - (oddCoeffs j).1)^2 = 0

private instance pass_dec (i j : Fin 30) : Decidable (pass i j) := by
  unfold pass
  infer_instance

/-- Soundness of the table is proved at the ordered pair itself.
The default value can only be used if it passes this same comparison. -/
private def covered (i : Fin 30) : Prop :=
  ∀ j, pass i j → (evenDict i ∩ oddDict j).card ≤ 2 →
    (pick i j).2 ≠ 0 ∧
    evenDict i = mount 0 (pick i j).2 (left (pick i j).1) ∧
    oddDict j = mount 0 (pick i j).2 (right (pick i j).1)

private instance covered_dec (i : Fin 30) : Decidable (covered i) := by
  unfold covered
  infer_instance

private theorem slice00 : covered 0 := by decide
private theorem slice01 : covered 1 := by decide
private theorem slice02 : covered 2 := by decide
private theorem slice03 : covered 3 := by decide
private theorem slice04 : covered 4 := by decide
private theorem slice05 : covered 5 := by decide
private theorem slice06 : covered 6 := by decide
private theorem slice07 : covered 7 := by decide
private theorem slice08 : covered 8 := by decide
private theorem slice09 : covered 9 := by decide
private theorem slice10 : covered 10 := by decide
private theorem slice11 : covered 11 := by decide
private theorem slice12 : covered 12 := by decide
private theorem slice13 : covered 13 := by decide
private theorem slice14 : covered 14 := by decide
private theorem slice15 : covered 15 := by decide
private theorem slice16 : covered 16 := by decide
private theorem slice17 : covered 17 := by decide
private theorem slice18 : covered 18 := by decide
private theorem slice19 : covered 19 := by decide
private theorem slice20 : covered 20 := by decide
private theorem slice21 : covered 21 := by decide
private theorem slice22 : covered 22 := by decide
private theorem slice23 : covered 23 := by decide
private theorem slice24 : covered 24 := by decide
private theorem slice25 : covered 25 := by decide
private theorem slice26 : covered 26 := by decide
private theorem slice27 : covered 27 := by decide
private theorem slice28 : covered 28 := by decide
private theorem slice29 : covered 29 := by decide

private theorem columns_covered (i : Fin 30) : covered i := by
  fin_cases i
  · exact slice00
  · exact slice01
  · exact slice02
  · exact slice03
  · exact slice04
  · exact slice05
  · exact slice06
  · exact slice07
  · exact slice08
  · exact slice09
  · exact slice10
  · exact slice11
  · exact slice12
  · exact slice13
  · exact slice14
  · exact slice15
  · exact slice16
  · exact slice17
  · exact slice18
  · exact slice19
  · exact slice20
  · exact slice21
  · exact slice22
  · exact slice23
  · exact slice24
  · exact slice25
  · exact slice26
  · exact slice27
  · exact slice28
  · exact slice29

theorem shifted_columns {P N : Finset F₁₁}
    (p4 : P.card = 4) (n4 : N.card = 4)
    (ep : (∑ x ∈ P,x) = 0) (en : (∑ x ∈ N,x) = 1)
    (fit : (P ∩ N).card ≤ 2) (lead : pencilBarrier P N = 0) :
    ∃ k : Fin 37, ∃ d : F₁₁, d ≠ 0 ∧ P = mount 0 d (left k) ∧ N = mount 0 d (right k) := by
  obtain ⟨i,rfl⟩ := evenDict_covers p4 ep
  obtain ⟨j,rfl⟩ := oddDict_covers n4 en
  have g : pass i j := by
    rw [pass,← evenDict_coeff i,← oddDict_coeff j]
    exact lead
  exact ⟨(pick i j).1,(pick i j).2,columns_covered i j g fit⟩

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
