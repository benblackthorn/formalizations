module

public import Cyc22DigitsLabelCentralFlatQuadSevenReceipt

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.TripleJets
  renaming change_same → zero_affine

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

theorem flip_half : ∀ d : F, d ≠ 0 → d ∈ allowed false ∨ -d ∈ allowed false := by decide

theorem sign_ignored (X : Keys) (h : changeKeys 0 (-1) X = X) (w d : F) :
    changeKeys w (-d) X = changeKeys w d X := by
  simpa only [mul_zero,add_zero,mul_neg_one] using
    (compose_keys w d 0 (-1) X).symm.trans (congrArg (changeKeys w d) h)

theorem pay_columns (w : F) (hd : d ≠ 0) (hg : g.fixed) :
    ∃ e ∈ allowed false,
      changeKeys w e g.d = changeKeys w d g.d ∧ changeKeys w e g.j = changeKeys w d g.j := by
  rcases flip_half d hd with hp|hp
  · exact ⟨d,hp,rfl,rfl⟩
  exact ⟨-d,hp,sign_ignored _ hg.1 w d,sign_ignored _ hg.2 w d⟩

theorem funded (g : Sheet) (hy : Y.card = 4) (ht : T.card = 4)
    (h0 : average Y = 0) (hm : ModeFits Y T a) (hf : average T = 1 → g.fixed)
    (x w : F) (hd : d ≠ 0) :
    (seatOf g (dataAt Y) (dataAt T) (average T)).contains
      (changeKeys x a Y) (changeKeys x a T) (changeKeys w d g.d) (changeKeys w d g.j) := by
  have hy' := (row_read hy).2
  rw [h0,zero_affine] at hy'
  have ht' := (row_read ht).2
  have hd' : ∃ e : F, a ∈ allowed (decide (average T = 1)) ∧
      e ∈ allowed (!(decide (average T = 1))) ∧
      changeKeys w e g.d = changeKeys w d g.d ∧ changeKeys w e g.j = changeKeys w d g.j := by
    rcases hm with ⟨hz,_,ha⟩ | ⟨hz,ha⟩
    · rw [hz,show decide ((0 : F) = 1) = false by decide]
      exact ⟨d,ha,allowed_full.mpr hd,rfl,rfl⟩
    obtain ⟨e,he,he'⟩ := pay_columns w hd (hf hz)
    rw [hz,show decide ((1 : F) = 1) = true by decide]
    exact ⟨e,ha,he,he'⟩
  obtain ⟨e,ha,he,hD,hJ⟩ := hd'
  exact ⟨x,a,w,e,ha,he,congrArg (changeKeys x a) hy',
    congrArg (changeKeys x a) ht',hD,hJ⟩

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
