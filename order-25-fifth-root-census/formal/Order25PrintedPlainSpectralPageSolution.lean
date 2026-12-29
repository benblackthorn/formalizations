module

public import Order25PrintedPlainSpectralPageStatement
import Order25PlainSpectralPageCard

/-! Count the constant-profile spectral classes, including the class of the zero phase. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapData

open GapPair.Projected.General (basic digit_at letter)
open GapPair.Projected.FourierRigidity
  (PlainSpectralGaugePage abc at_sparse axes sparse plain_spectral_gauge_card)

private theorem printed_letter_read (T : PhaseTable) :
    letter basic T = ProfileData.entry ProfileData.plain (fun s k => T (s,k)) := by
  funext i j
  rw [digit_at]
  change i.2*j.1 + T (i.1,j.1) + j.2*i.1 =
    i.2*j.1 + i.1*j.2 + T (i.1,j.1)
  rw [add_right_comm (i.2*j.1) (T (i.1,j.1)) (j.2*i.1),mul_comm j.2 i.1]

private theorem printed_spectrum_read (T : PhaseTable) :
    (angular (ProfileData.entry ProfileData.plain (fun s k => T (s,k))) 1).charpoly =
        fourier ↔
      (GapPair.Projected.angular phase (letter basic T) 1).charpoly = fourier := by
  rw [GapPair.Projected.positive_angle,printed_letter_read]

/-- This equivalence preserves the literal element of the original gauge
quotient in both directions, not just the cardinality or a coefficient list. -/
private def printed_native_pages : PrintedPlainSpectralPage ≃ PlainSpectralGaugePage := by
  refine Equiv.subtypeEquiv (Equiv.refl _) ?_
  intro a
  constructor
  · intro hq
    obtain ⟨T,e,h⟩ := hq
    change a = ProfileData.page ProfileData.plain (axes T) at e
    exact ⟨T,e,(printed_spectrum_read T).mp h⟩
  · intro hq
    obtain ⟨T,e,h⟩ := hq
    change a = ProfileData.page ProfileData.plain (fun s k => T (s,k)) at e
    exact ⟨T,e,(printed_spectrum_read T).mpr h⟩

theorem printed_plain_spectral_page_count_native :
    Nat.card PrintedPlainSpectralPage = 125 :=
  (Nat.card_congr printed_native_pages).trans plain_spectral_gauge_card

theorem printedPlainSpectralPageCount : printedPlainSpectralPageClaim :=
  printed_plain_spectral_page_count_native

private theorem printed_zero_spectrum :
    (angular (ProfileData.entry ProfileData.plain (fun _ _ => 0)) 1).charpoly = fourier := by
  apply (printed_spectrum_read (fun _ => 0)).mpr
  have hs : sparse (0:F) 0 0 = (fun _ : Axis => 0) := by
    funext i
    simp only [sparse,zero_mul,add_zero]
  simpa only [abc,hs] using at_sparse (0:F) 0 0

/-- The original zero-offset representative is not an excluded degeneracy. -/
private def printed_zero_gauge_page : PrintedPlainSpectralPage :=
  ⟨ProfileData.page ProfileData.plain (fun _ _ => 0),
    ⟨fun _ => 0,rfl,printed_zero_spectrum⟩⟩

theorem printedPlainSpectralPageLiteral :
    Nat.card PrintedPlainSpectralPage = 125 ∧
      ∃ q : PrintedPlainSpectralPage, q.val = ProfileData.page ProfileData.plain (fun _ _ => 0) :=
  ⟨printedPlainSpectralPageCount,printed_zero_gauge_page,rfl⟩

theorem printedPlainSpectralPageNativeLiteral :
    0 < Nat.card PrintedPlainSpectralPage ∧
      ∃ q : PrintedPlainSpectralPage, q.val = ProfileData.page ProfileData.plain (fun _ _ => 0) :=
  ⟨by rw [printed_plain_spectral_page_count_native]; decide,printed_zero_gauge_page,rfl⟩

/-- The mutation silently removes the actual zero page but keeps the claimed
125; a genuine page of the printed carrier is then omitted. -/
theorem printedPlainSpectralPageWithoutZero_refuted :
    ¬ (Nat.card {q : PrintedPlainSpectralPage //
      q.val ≠ ProfileData.page ProfileData.plain (fun _ _ => 0)} = 125) := by
  intro h
  let WithoutZero := {q : PrintedPlainSpectralPage //
    q.val ≠ ProfileData.page ProfileData.plain (fun _ _ => 0)}
  change Nat.card WithoutZero = 125 at h
  let : Finite PrintedPlainSpectralPage := Nat.finite_of_card_ne_zero (by
    rw [printed_plain_spectral_page_count_native]
    decide)
  have onto : Function.Surjective (Subtype.val : WithoutZero → PrintedPlainSpectralPage) :=
    ((Nat.bijective_iff_injective_and_card _).2
      ⟨fun _ _ hEq => Subtype.ext hEq,h.trans printed_plain_spectral_page_count_native.symm⟩).2
  obtain ⟨q,hq⟩ := onto printed_zero_gauge_page
  exact q.property (congrArg Subtype.val hq)

end LegendrePairs.Order25.FifthCensus.GapData
end
