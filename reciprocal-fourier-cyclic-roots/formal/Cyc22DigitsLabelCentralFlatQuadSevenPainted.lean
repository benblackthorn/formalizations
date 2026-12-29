module

public import Cyc22DigitsLabelCentralFlatQuadSevenSigns

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

open Unwind

variable {a d x w u v : F} {s t : Seat} {S : Finset Seat}

theorem pull_nodes (w : F) (hd : d ≠ 0) (D J : Keys) :
    Low.nodes (unplace w d D) (unplace w d J) = unplace w d (Low.nodes D J) :=
  move_inter (-(d⁻¹*w)) (inv_ne_zero hd) D J

theorem pull_rest (w : F) (hd : d ≠ 0) (D J : Keys) :
    rest (unplace w d D) (unplace w d J) = unplace w d (rest D J) :=
  move_rest (-(d⁻¹*w)) (inv_ne_zero hd) D J

theorem on_sheet (jet : Low.Jets q) (f : Frame Y T D J) (h : Singular q Y T D J)
    {i : Fin 3} (hd : d ≠ 0) (hh : changeKeys w d (hub i) = Low.nodes D J) :
    unplace w d (rest D J) ∈ plusChoices (hub i) := by
  have ha := inv_ne_zero hd
  have hu : (1 : F) ≠ 0 := by decide
  have f' := f.travel 0 (-(d⁻¹*w)) hu ha
  have h' := ride f h 0 (-(d⁻¹*w)) hu ha
  have hm : rest (unplace w d D) (unplace w d J) ∈
      plusChoices (Low.nodes (unplace w d D) (unplace w d J)) :=
    candidates jet f' h'
  rwa [pull_rest w hd,pull_nodes w hd,← hh,take_out w hd] at hm

/-- Normalize only the negative singleton set. Its companion
is then forced into one of the fifteen signed types up to an
affine change. Neither split nor row moments have been chosen. -/
theorem apply_paint (jet : Low.Jets q) (f : Frame Y T D J) (h : Singular q Y T D J) :
    ∃ (i : Fin 15) (w d : F), d ≠ 0 ∧
      changeKeys w d (paint i).n = Low.nodes D J ∧
      changeKeys w d (paint i).p = rest D J := by
  obtain ⟨i,w,d,hd,hh⟩ := anchor_nodes f
  have hc := on_sheet jet f h hd hh
  obtain ⟨r,hr,hp⟩ := Finset.mem_image.mp (positive_cut i hc)
  obtain ⟨hu,hn⟩ := offered i r hr
  have hj (X : Keys) : changeKeys w d (changeKeys 0 r.2 X) = changeKeys w (d*r.2) X := by
    rw [compose_keys,mul_zero,add_zero]
  refine ⟨r.1,w,d*r.2,mul_ne_zero hd hu,?_,?_⟩
  · rw [← hj]
    exact (congrArg (changeKeys w d) hn).trans hh
  rw [← hj]
  exact (congrArg (changeKeys w d) hp).trans (put_back w hd _)

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
