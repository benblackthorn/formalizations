module

public import Cyc22DigitsLabelCentralFlatQuadSevenSplits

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

variable {g : Sheet} {G : Finset Sheet} {L M : Triple} {δ : F}

theorem actual_columns (jet : Low.Jets q) : Columns sheets q := by
  intro Y T D J f h
  obtain ⟨i,w,d,hd,hn,hp⟩ := apply_paint jet f h
  have f₀ : Frame (changeKeys 0 1 Y) (changeKeys 0 1 T) (unplace w d D) (unplace w d J) :=
    f.travel 0 (-(d⁻¹*w)) (by decide : (1 : F) ≠ 0) (inv_ne_zero hd)
  have hn' : Low.nodes (unplace w d D) (unplace w d J) = (paint i).n := by
    rw [pull_nodes w hd,← hn,take_out w hd]
  have hp' : rest (unplace w d D) (unplace w d J) = (paint i).p := by
    rw [pull_rest w hd,← hp,take_out w hd]
  have hm := split_cut i (restore_sheet f₀ (paint i) hn' hp')
  rcases Finset.mem_union.mp hm with hg|hs
  · exact ⟨_,sheet_mem hg,.inl ⟨w,d,hd,put_back w hd D,put_back w hd J⟩⟩
  obtain ⟨g,hg,he⟩ := Finset.mem_image.mp hs
  have hD : g.j = unplace w d D := congrArg Sheet.d he
  have hJ : g.d = unplace w d J := congrArg Sheet.j he
  exact ⟨g,sheet_mem hg,.inr ⟨w,d,hd,by rw [hJ,put_back w hd],by rw [hD,put_back w hd]⟩⟩

theorem upper_on_sheets (jet : Low.Jets q) (law : Law q)
    (pay : Purchases sheets S) (hc : S.card ≤ 49) : Upper q :=
  upper_of_charges jet law (actual_columns jet) pay hc

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
