module

public import RFT31P1827LagCertificate
public import RFT31OriginalSixCandidate

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot.FaceBridge

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
open NinthRoster Mod60

/-- Difference of destination labels (left endpoint minus right endpoint). -/
abbrev gapH (Y : Digits) (b : Bool) (i j : Time) : ℤ :=
  Y.height b i - Y.height b j

/-- Integer difference of colours at two positions on the same strand. -/
abbrev gapC (Y : Digits) (b : Bool) (i j : Time) : ℤ :=
  (Y.color b i : ℤ) - (Y.color b j : ℤ)

/-- Negate the value when the bit is set. -/
abbrev signAt := @Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P1827Certificate.signed

/-- Input side selected by the swap flag. -/
abbrev sourceBit (m : Move60) (b : Bool) := toggle m.frame.swap b

/-- Source position after the signed time transformation and shift. -/
abbrev siteAt (m : Move60) (b : Bool) (i : Time) : Time :=
  if m.frame.rev b then m.frame.shift b - (m.frame.time : Time) * i
  else m.frame.shift b + (m.frame.time : Time) * i

/-- Gap on the selected source strand with the reversal sign. -/
abbrev signedGap (F : Digits → Bool → Time → Time → ℤ)
    (X : Digits) (m : Move60) (b : Bool) (i j : Time) : ℤ :=
  signAt (m.frame.rev b) (F X (sourceBit m b) (siteAt m b i) (siteAt m b j))

private theorem divided18 {u v a : ℤ} (hu : -2 ≤ u ∧ u ≤ 2) (hv : -2 ≤ v ∧ v ≤ 2)
    (h : (60 : ℤ) ∣ 5*a + 12*(u-v)) : u = v ∧ (12 : ℤ) ∣ a := by
  obtain ⟨k,hk⟩ := h
  have uv : u=v := by omega
  exact ⟨uv,k,by omega⟩

theorem height_limit {X : Digits} (hx : Mod60.narrow X) (b : Bool) (i j : Time) :
    -2 ≤ gapH X b i j ∧ gapH X b i j ≤ 2 := by
  have e := hx b i
  have f := hx b j
  unfold gapH
  omega

private theorem sign_limit {u : ℤ} (e : Bool) (h : -2 ≤ u ∧ u ≤ 2) :
    -2 ≤ signAt e u ∧ signAt e u ≤ 2 := by
  cases e <;> simp [signAt,P1827Certificate.signed] <;> omega

private theorem moved_gap (X : Digits) (m : Move60) (b : Bool) (i j : Time) :
    movedDigit X m b i - movedDigit X m b j =
      10 * signedGap gapC X m b i j + Mod60.shift m * signedGap gapH X m b i j := by
  unfold movedDigit signedGap sourceBit siteAt signAt P1827Certificate.signed gapC gapH digit
  cases m.frame.rev b <;> simp <;> ring

/-- Exact height recovery mod 5 comes before division by 5 in the colour
congruence. The parameter reflection and the shore reversal are separate. -/
theorem read_move {X Y : Digits} (hx : Mod60.narrow X) (hy : Mod60.narrow Y)
    {m : Move60} (ok : accept X Y m = true) (b : Bool) (i j : Time) :
    gapH Y b i j = signAt m.reflect (signedGap gapH X m b i j) ∧
    (12 : ℤ) ∣ 2 * gapC Y b i j - 2 * signedGap gapC X m b i j -
      (m.phase.val : ℤ) * signedGap gapH X m b i j := by
  unfold accept at ok
  have w := of_decide_eq_true ok
  have d := dvd_sub (w b i) (w b j)
  apply divided18 (height_limit hy b i j)
    (sign_limit m.reflect (sign_limit (m.frame.rev b)
      (height_limit hx (sourceBit m b) (siteAt m b i) (siteAt m b j))))
  rw [show 5 * (2 * gapC Y b i j - 2 * signedGap gapC X m b i j -
          (m.phase.val : ℤ) * signedGap gapH X m b i j) +
        12 * (gapH Y b i j - signAt m.reflect (signedGap gapH X m b i j)) =
      (baseDigit Y b i - movedDigit X m b i) - (baseDigit Y b j - movedDigit X m b j) by
    rw [show (baseDigit Y b i - movedDigit X m b i) -
          (baseDigit Y b j - movedDigit X m b j) =
        (baseDigit Y b i - baseDigit Y b j) - (movedDigit X m b i - movedDigit X m b j)
        by ring, moved_gap]
    have a : baseDigit Y b i - baseDigit Y b j =
        10 * gapC Y b i j + 12 * gapH Y b i j := by
      unfold baseDigit digit gapC gapH
      ring
    rw [a]
    unfold Mod60.shift
    cases m.reflect <;> simp only [signAt,P1827Certificate.signed, P1827Certificate.signed,
        Bool.false_eq_true,
        ↓reduceIte] <;> ring]
  exact d

end RFT31.OriginalSix.Pilot.FaceBridge
