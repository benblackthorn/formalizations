module

public import Cyc22ActualPositiveTransformRelationSupport
public import Cyc22ActualTwoCutSupportCards
public import Cyc22CanonicalGenericChannels
public import Mathlib.Data.Finset.Card

public section

/-! Reindex actual Fin 22 nonzero supports by the two literal CRT parity fibres. For an actual
same-q relation, nonzero coefficients in both physical parities on both shores make a,b and
a+b,a−b all live. The input here uses the original Fourier coefficients, while the negative
coordinate coefficients are the output; no site reflection occurs. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval supportSites)

/-- Embedding of the residue field as the sites of one CRT parity. -/
def c22ActualCRTParityEmbedding (s : Fin 2) : ZMod 11 ↪ Fin 22 where
  toFun := c22ActualSiteAtCRT s
  inj' := by
    intro x y h
    simpa only [c22ActualSiteAtCRT_residue] using congrArg c22ActualSiteResidue h

theorem c22_actualSiteAtCRT_of_ownedParity (a : Fin 22) (s : Fin 2)
    (h : a.val % 2 = s.val) : c22ActualSiteAtCRT s (c22ActualSiteResidue a) = a := by
  have hParity : c22ActualSiteParity a = s := Fin.ext h
  have hSite : c22ActualSiteAtCRT (c22ActualSiteParity a) (c22ActualSiteResidue a) = a :=
    c22ActualSiteCRTEquiv.left_inv a
  simpa only [hParity] using hSite

theorem c22Actual_crtParitySupport_map (w : Fin 22 → ℂ) (s : Fin 2) :
    (supportSites (c22ActualCRTParityWord w s)).map (c22ActualCRTParityEmbedding s) =
      c22ActualLiteralParitySlice (c22ActualWordSupport w) s := by
  classical
  ext a
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp h
    have hWord : w (c22ActualSiteAtCRT s r) ≠ 0 := by
      exact (Finset.mem_filter.mp hr).2
    have hParity : (c22ActualSiteAtCRT s r).val % 2 = s.val :=
      congrArg Fin.val (c22ActualSiteAtCRT_parity s r)
    change c22ActualSiteAtCRT s r ∈ c22ActualLiteralParitySlice (c22ActualWordSupport w) s
    simpa only [c22ActualLiteralParitySlice, c22ActualWordSupport,
      Finset.mem_filter, Finset.mem_univ, true_and] using And.intro hWord hParity
  · intro h
    have hWordParity : w a ≠ 0 ∧ a.val % 2 = s.val := by
      simpa only [c22ActualLiteralParitySlice, c22ActualWordSupport,
        Finset.mem_filter, Finset.mem_univ, true_and] using h
    have hSite := c22_actualSiteAtCRT_of_ownedParity a s hWordParity.2
    refine Finset.mem_map.mpr ⟨c22ActualSiteResidue a, ?_, hSite⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa only [c22ActualCRTParityWord, hSite] using hWordParity.1

theorem c22Actual_crtParitySupport_card (w : Fin 22 → ℂ) (s : Fin 2) :
    (supportSites (c22ActualCRTParityWord w s)).card =
      (c22ActualLiteralParitySlice (c22ActualWordSupport w) s).card := by
  simpa only [Finset.card_map] using congrArg Finset.card (c22Actual_crtParitySupport_map w s)

theorem c22Actual_wordSupport_card_eq_crtParityCards (w : Fin 22 → ℂ) :
    (c22ActualWordSupport w).card = (supportSites (c22ActualCRTParityWord w 0)).card +
      (supportSites (c22ActualCRTParityWord w 1)).card := by
  let S := c22ActualWordSupport w
  have hOther : S.filter (fun a : Fin 22 => ¬ a.val % 2 = (0 : Fin 2).val) =
      c22ActualLiteralParitySlice S 1 := by
    ext a
    have hParity : (¬ a.val % 2 = (0 : Fin 2).val) ↔ a.val % 2 = (1 : Fin 2).val := by
      have ha := Nat.mod_lt a.val (by decide : (0 : ℕ) < 2)
      change a.val % 2 ≠ 0 ↔ a.val % 2 = 1
      omega
    simp only [c22ActualLiteralParitySlice, Finset.mem_filter, hParity]
  have hTotal := Finset.card_filter_add_card_filter_not (s := S)
    (fun a : Fin 22 => a.val % 2 = (0 : Fin 2).val)
  rw [hOther] at hTotal
  rw [c22Actual_crtParitySupport_card w 0, c22Actual_crtParitySupport_card w 1]
  exact hTotal.symm

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
