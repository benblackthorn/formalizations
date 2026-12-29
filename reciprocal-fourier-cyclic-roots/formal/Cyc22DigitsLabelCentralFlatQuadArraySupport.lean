module

public import Cyc22DigitsLabelCentralFlatQuadLitArray

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {x w a₀ d : F} {p : Masks} {b₀ c₀ : Bool} {y t : Quartet} {N : Keys}

variable {X Y : Array11} {u v : F} {E : Keys}

theorem changed_union (w d : F) (N E : Keys) :
    changeKeys w d (N ∪ E) = changeKeys w d N ∪ changeKeys w d E := by
  rw [changeKeys,Finset.image_union]

theorem Witness.read (h : Witness X Y y t u v N E) (q : C22ProjectiveRoot) (x w : F)
    (ha : a₀ ≠ 0) (hd : d ≠ 0) :
    let A := castWord q x a₀ w d X
    let B := castWord q x a₀ w d Y
    live A = (positions (shift4 x a₀ t))ᶜ ∧
    live B = positions (shift4 x a₀ y) ∧
    live (ft q (A+B)) = (bright (changeKey w d v) (changeKeys w d N))ᶜ ∧
    live (ft q (A-B)) = (dark (changeKey w d u) (changeKeys w d N) ∪ changeKeys w d E)ᶜ := by
  dsimp only
  rw [shift_sites,shift_sites,← changed_bright w v hd,← changed_dark,← changed_union]
  refine ⟨transported_live ha (fun s => (cast_null q x w ha hd h.ax s).trans (h.sx s)),
    ?_,transported_live hd (fun s => (cast_plus q x w ha hd h.ax h.ay s).trans (h.px s)),
    transported_live hd (fun s => (cast_minus q x w ha hd h.ax h.ay s).trans (h.py s))⟩
  have hr := transported_live (A := castWord q x a₀ w d Y) (r := x) (L := (positions y)ᶜ)
    ha (fun s => (cast_null q x w ha hd h.ay s).trans ((h.sy s).trans Finset.mem_compl.symm))
  rwa [changed_compl x ha,compl_compl] at hr

theorem suppress_live {A : Signal} {S D : Keys} (hs : live A = Dᶜ) (h : S ⊆ D) :
    Zeros S A := by
  intro i hi
  by_contra hn
  have he := live_mem.mpr hn
  rw [hs] at he
  exact Finset.mem_compl.mp he (h hi)

theorem controls_live {A : Signal} {S : Keys} (hs : live A = S) : Within S A :=
  fun _ hi => hs ▸ (live_mem.mpr hi)

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
