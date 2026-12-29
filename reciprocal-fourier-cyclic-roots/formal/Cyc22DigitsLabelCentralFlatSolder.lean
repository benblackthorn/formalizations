module

public import Cyc22DigitsLabelCentralFlatSignature
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Word assembled from two residue signals on alternate parities. -/
@[expose] def solder (A B : Signal) : Word := fun i =>
  if c22ActualSiteParity i = 0 then A (c22ActualSiteResidue i) else B (c22ActualSiteResidue i)

theorem solder_keys (A B : Signal) :
    c22ActualCRTParityWord (solder A B) 0 = A ∧
    c22ActualCRTParityWord (solder A B) 1 = B := by
  constructor <;> funext x <;>
    simp only [c22ActualCRTParityWord,solder,c22ActualSiteAtCRT_parity,
      c22ActualSiteAtCRT_residue,ite_true,ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

theorem solder_spectrum (q : C22ProjectiveRoot) (A B : Signal) :
    c22ActualCRTParityWord (c22ActualPositiveTransform q (solder A B)) 0 = ft q (A+B) ∧
    c22ActualCRTParityWord (c22ActualPositiveTransform q (solder A B)) 1 = ft q (A-B) := by
  constructor
  · funext r
    have h := (c22ActualPositiveTransform_crt_channels q (solder A B) r).1
    rw [(solder_keys A B).1,(solder_keys A B).2] at h
    exact h
  · funext r
    have h := (c22ActualPositiveTransform_crt_channels q (solder A B) r).2
    rw [(solder_keys A B).1,(solder_keys A B).2] at h
    exact h

/-- Support of a residue signal. -/
@[expose] def live (A : Signal) : Keys := by
  classical
  exact Finset.univ.filter fun i => A i ≠ 0

theorem live_mem {i : F} {A : Signal} : i ∈ live A ↔ A i ≠ 0 := by
  classical
  simp only [live,Finset.mem_filter,Finset.mem_univ,true_and]

theorem live_neg (A : Signal) : live (-A) = live A := by
  ext i
  rw [live_mem,live_mem,Pi.neg_apply,neg_ne_zero]

theorem live_word {w : Word} {A B : Signal}
    (hw : c22ActualCRTParityWord w 0 = A ∧ c22ActualCRTParityWord w 1 = B) :
    (c22ActualWordSupport w).card = (live A).card + (live B).card := by
  have he (s : Fin 2) :
      keys (c22ActualWordSupport w) s = live (c22ActualCRTParityWord w s) := by
    ext x
    rw [mem_keys,in_support,live_mem]; rfl
  rw [← key_total,he,he,hw.1,hw.2]

/-- Both supports of one original word; zero transform sites are
not confused with the support of the untransformed word. -/
abbrev TraceWord (q : C22ProjectiveRoot) (U V : Shore) (A B : Signal) : Prop :=
  ∃ w, WordOn q U V w ∧
    (c22ActualWordSupport w).card = (live A).card + (live B).card ∧
    (c22ActualWordSupport (c22ActualPositiveTransform q w)).card =
      (live (ft q (A+B))).card + (live (ft q (A-B))).card

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
