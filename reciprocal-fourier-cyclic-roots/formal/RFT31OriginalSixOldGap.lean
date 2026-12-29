module

public import RFT31OriginalSixDifferences

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot.FaceBridge

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
open NinthRoster Mod60

private theorem even_index (a : Fin 29) (m : Move60) (b : Bool) (i j : Time) :
    (2 : ℤ) ∣ signedGap gapC (indexedStart a) m b i j := by
  unfold signedGap signAt P1827Certificate.signed gapC indexedStart
  split <;> simp only [Nat.cast_mul,Nat.cast_ofNat] <;> omega

private theorem common_phase {a : Fin 29} {Y : Digits} (hy : Mod60.narrow Y)
    {m : Move60} (ok : accept (indexedStart a) Y m = true)
    {b : Bool} {i j : Time} (h : gapH Y b i j = 1) :
    (4 : ℤ) ∣ 2 * gapC Y b i j - signAt m.reflect (m.phase.val : ℤ) := by
  obtain ⟨q,d⟩ := read_move (indexed_narrow a) hy ok b i j
  rw [h] at q
  have ev := even_index a m b i j
  have s : signedGap gapH (indexedStart a) m b i j = signAt m.reflect 1 := by
    cases e : m.reflect <;> simp [e,signAt,P1827Certificate.signed] at q ⊢ <;> omega
  rw [s] at d
  obtain ⟨k,hk⟩ := ev
  obtain ⟨l,hl⟩ := d
  cases e : m.reflect <;>
    simp only [e,signAt,P1827Certificate.signed,Bool.false_eq_true,↓reduceIte,mul_one,
        mul_neg] at hl ⊢ <;> omega

/-- Two explicit unit-height increments contradict one common phase. -/
abbrev clash18 (Y : Digits) : Prop :=
  ∃ (b : Bool) (i j : Time) (a : Bool) (s t : Time),
    gapH Y b i j = 1 ∧ gapH Y a s t = 1 ∧
    ¬ (4 : ℤ) ∣ 2 * gapC Y b i j - 2 * gapC Y a s t

theorem unit_pairs (i : Fin 6) : clash18 (SixInputs.X i) := by
  fin_cases i
  · exact ⟨false,0,3,true,0,1,by decide⟩
  · exact ⟨false,0,2,false,0,3,by decide⟩
  · exact ⟨false,0,2,false,0,3,by decide⟩
  · exact ⟨true,0,3,false,0,1,by decide⟩
  · exact ⟨false,0,1,false,0,4,by decide⟩
  · exact ⟨false,0,1,false,0,2,by decide⟩

theorem old_not_extra (a : Fin 29) (i : Fin 6) :
    ¬ Mod60.direct (indexedStart a) (SixInputs.X i) := by
  rintro ⟨m,h⟩
  obtain ⟨b,j,k,c,s,t,p,q,r⟩ := unit_pairs i
  have u := common_phase (extra_narrow i) h p
  have v := common_phase (extra_narrow i) h q
  exact r (by omega)

end RFT31.OriginalSix.Pilot.FaceBridge
