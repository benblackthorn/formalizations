module

public import Cyc22DigitsLabelCentralFlatCarrier
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

variable {q : C22ProjectiveRoot} {U V : Shore} {w : Word}

/-- Word support paired with the zero set of its positive transform. -/
@[expose] def wordMask (q : C22ProjectiveRoot) (w : Word) : Masks :=
  (c22ActualWordSupport w,(c22ActualWordSupport (c22ActualPositiveTransform q w))ᶜ)

theorem in_support {i : Fin 22} : i ∈ c22ActualWordSupport w ↔ w i ≠ 0 := by
  simp only [c22ActualWordSupport,Finset.mem_filter,Finset.mem_univ,true_and]

theorem WordOn.below (h : WordOn q U V w) : Below (wordMask q w) (U,V) := by
  refine ⟨fun i hi => h.row i (in_support.mp hi),?_⟩
  intro j hj
  exact Finset.mem_compl.mpr fun hx => in_support.mp hx (h.column j hj)

theorem own_mask (hne : w ≠ 0) : WordOn q (wordMask q w).1 (wordMask q w).2 w := by
  refine ⟨hne,fun i hi => in_support.mpr hi,?_⟩
  intro j hj
  exact not_ne_iff.mp fun hn => Finset.mem_compl.mp hj (in_support.mpr hn)

/-- Equality, not mere containment. All constraints on the
minimal positive subface are obeyed by the original word. -/
theorem core_word (hw : WordOn q U V w) (he : loss q (sites (U,V)) = 1) :
    c22LabelResidualMaskEquiv (core q (sites (U,V))) = wordMask q w := by
  let B := c22LabelResidualMaskEquiv (core q (sites (U,V)))
  have hb : sites B = core q (sites (U,V)) := sites_mask _
  refine below_antisymm (B := wordMask q w) (A := B) ?_ (word_core hw he hb).below
  apply sites_subset.mp
  rw [hb]
  exact core_le_positive (sites_subset.mpr hw.below) (own_mask (q := q) hw.active).positive

/-- Both deletion counts use one relation. The second shore
is the *zero* set of its transform in residual-mask coordinates. -/
theorem line_word (hw : WordOn q U V w) (he : loss q (sites (U,V)) = 1) :
    lineBin q (U,V) =
    (11 - (c22ActualWordSupport w).card,
      11 - (c22ActualWordSupport (c22ActualPositiveTransform q w)).card) := by
  unfold lineBin
  rw [core_word hw he]
  change (11 - (c22ActualWordSupport w).card,
    ((c22ActualWordSupport (c22ActualPositiveTransform q w))ᶜ).card - 11) = _
  have ht := shore_size (c22ActualWordSupport (c22ActualPositiveTransform q w))
  exact Prod.ext rfl (show ((c22ActualWordSupport (c22ActualPositiveTransform q w))ᶜ).card - 11 =
    11 - (c22ActualWordSupport (c22ActualPositiveTransform q w)).card by omega)

/-- A genuine nonzero word and the fitting cap together give
rank ten on exactly these labels. -/
theorem word_ten (hu : U.card = 11) (hv : V.card = 11) (hf : Fits (U,V))
    (hw : WordOn q U V w) :
    (c22OrderedFourierMinor q U V).rank = 10 ∧ loss q (sites (U,V)) = 1 := by
  have hp := hw.positive
  have ht := C22Digits.Center.rank_ten q hu hv hf
  simp only [loss_sites] at hp ⊢
  change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at hp
  change (c22OrderedFourierMinor q U V).rank = 10 ∧
    (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) = 1
  omega

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
