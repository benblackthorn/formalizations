module

public import RFT31P1827LagCertificate
public import RFT31Mu12Residue
import RFT31P17Literal

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P1827Certificate

open Mu12Residue (bin)

variable {A : Type} [CommRing A]

/-- Map the actual signed integer coefficients, without passing through natural casts. -/
abbrev residueCoeff (Q : Ideal A) (a : Nat → Int) (h : Time) : A ⧸ Q :=
  Ideal.Quotient.mk Q (a h.val : A)

private theorem bin_map (Q : Ideal A) (a : Nat → Int) (e : Bool) :
    bin (residueCoeff Q a) e =
      ((Int.castRingHom (A ⧸ Q)) (bin (fun h => a h.val) e)) := by
  rw [show (Int.castRingHom (A ⧸ Q)) (bin (fun h => a h.val) e) =
      ∑ h : Time, (Int.castRingHom (A ⧸ Q))
        (if e then (if h.val % 2 = 0 then a h.val else 0)
          else (if h.val % 2 = 0 then 0 else a h.val)) by exact map_sum _ _ _]
  apply Finset.sum_congr rfl
  intro h _
  cases e <;> by_cases hp : h.val % 2 = 0 <;>
    simp [residueCoeff, hp]

/-- Static comparison of the finite, ordered parity selectors, not a Fourier computation. -/
private theorem parity_index (b e : Bool) :
    bin (fun h => a18 b h.val) e = paritySum (a18 b) (if e then 0 else 1) ∧
    bin (fun h => a27one b h.val) e = paritySum (a27one b) (if e then 0 else 1) ∧
    bin (fun h => a27two b h.val) e = paritySum (a27two b) (if e then 0 else 1) := by
  cases b <;> cases e <;> decide

theorem residue_bins (Q : Ideal A) (b e : Bool) :
    bin (residueCoeff Q (a18 b)) e = 0 ∧
    bin (residueCoeff Q (a27one b)) e = 0 ∧
    bin (residueCoeff Q (a27two b)) e = 0 := by
  obtain ⟨a0,a1,b0,b1,c0,c1⟩ := parity_sums b
  obtain ⟨i,j,k⟩ := parity_index b e
  refine ⟨?_, ?_, ?_⟩
  · rw [bin_map, i]
    cases e <;> simp [a0, a1]
  · rw [bin_map, j]
    cases e <;> simp [b0, b1]
  · rw [bin_map, k]
    cases e <;> simp [c0, c1]

/-- Same support after the half-turn, strengthened to the exact
even-difference certificate on the signed input digits. -/
private theorem half_shift_even (b : Bool) (h : Time) :
    (2 : Int) ∣ a27two b h.val - a27one b (h + 13).val := by
  refine P17.time_cases (P := fun h =>
    (2 : Int) ∣ a27two b h.val - a27one b (h + 13).val) ?_ h
  intro i
  cases b <;> fin_cases i <;> decide

theorem residue_half_shift (Q : Ideal A) [CharP (A ⧸ Q) 2] (b : Bool) :
    residueCoeff Q (a27two b) =
      fun h => residueCoeff Q (a27one b) (h + 13) := by
  funext h
  obtain ⟨n, hn⟩ := half_shift_even b h
  have hz : (2 : A ⧸ Q) = 0 := CharP.cast_eq_zero _ 2
  apply sub_eq_zero.mp
  simp only [residueCoeff, map_intCast]
  rw [← Int.cast_sub, hn, Int.cast_mul]
  simp [hz]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P1827Certificate
