module

public import Cyc22DigitsLabelCentralFlatQuadArraySupport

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

theorem Witness.channels (h : Witness X Y y t u v N E) (q : C22ProjectiveRoot) (x w : F)
    (ha : a₀ ≠ 0) (hd : d ≠ 0) :
    Border q (changeKey w d u) (changeKey w d v) (changeKeys w d N)
      (shift4 x a₀ y) (shift4 x a₀ t) (castWord q x a₀ w d X) (castWord q x a₀ w d Y) := by
  obtain ⟨hl,hr,hp,hm⟩ := h.read q x w ha hd
  refine ⟨controls_live hl,controls_live hr,suppress_live hp (fun _ hi => hi),
    suppress_live hm (fun _ hi => Finset.mem_union.mpr (.inl hi)),?_⟩
  rintro ⟨_,hz⟩
  have hy : (shift4 x a₀ y).1 ∈ positions (shift4 x a₀ y) := Finset.mem_insert_self _ _
  rw [← hr,hz,live_mem] at hy
  exact hy rfl

theorem moved_card (w : F) (hd : d ≠ 0) (S : Keys) :
    (changeKeys w d S).card = S.card :=
  Finset.card_image_of_injective _ (change_inj w hd)

theorem Witness.sizes (h : Witness X Y y t u v N E) (q : C22ProjectiveRoot) (x w : F)
    (ha : a₀ ≠ 0) (hd : d ≠ 0) (hy : Separated y) (ht : Separated t)
    (hv : v ∉ N) (hn : N.card = 4) :
    channelBin q (castWord q x a₀ w d X) (castWord q x a₀ w d Y) =
      (0,11-(5+(11-(dark u N ∪ E).card))) := by
  obtain ⟨hl,hr,hp,hm⟩ := h.read q x w ha hd
  rw [channelBin,hl,hr,hp,hm,← changed_bright w v hd,← changed_dark,← changed_union,
    ← changed_compl w hd,bright,compl_compl,moved_card w hd,Finset.card_insert_of_notMem hv,hn,
    Finset.card_compl,Finset.card_compl,moved_card w hd,ZMod.card,
    four_sites (shift_clean x ha hy),four_sites (shift_clean x ha ht)]

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
