module

public import Cyc22ErasePrescribe
public import Cyc22EraseForce

public section

/- On the literal 11+11 marks there is no second kernel premise.
   A zero proposed gauge slot is not allowed in either direction. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- Coordinate pulse equal to one exactly at the chosen index. -/
@[expose] def probe (j i : G) : ℂ := if i = j then 1 else 0

theorem read_probe (T : Finset G) (f : G → ℂ) (j : G) (hj : j ∈ T) :
    (∑ i ∈ T, f i * probe j i) = f j := by
  calc
    _ = ∑ i ∈ T, if i = j then f j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = j
      · simp [probe,h]
      · simp [probe,h]
    _ = _ := by simp [hj]

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

theorem Germ.kernels11 (m : Germ R q k h w)
    (ca : (A q k).card = 11) (cb : (B q k).card = 11)
    (line : PrimalLine q k w) (gauge : Gauges m) : Kernels q k h w := by
  refine ⟨line,?_⟩
  intro d b annihilate time freq
  have other : Supported q k d b := ⟨annihilate,time,freq⟩
  obtain ⟨I,hi,_⟩ := gauge.secondary
  obtain ⟨L,hl,_⟩ := gauge.time
  let c := d I / h I
  have fixed : d I - c * h I = 0 := by
    rw [show c * h I = d I from div_mul_cancel₀ _ hi,sub_self]
  have residual := test_remaining m line ca cb I L hi hl other c fixed
  refine ⟨c,?_,?_⟩
  · intro i
    by_cases mem : i ∈ A q k
    · have e := residual (probe i) (fun _ => 0)
      rw [read_probe (A q k) (fun x => d x-c*h x) i mem] at e
      apply sub_eq_zero.mp
      simpa using e
    · have off := Finset.mem_compl.mpr mem
      rw [time i off,m.supported.time i off,mul_zero]
  · intro j
    by_cases mem : j ∈ B q k
    · have e := residual (fun _ => 0) (probe j)
      rw [read_probe (B q k) (fun x => b x-c*u0 q h x) j mem] at e
      apply sub_eq_zero.mp
      simpa using e
    · have off := Finset.mem_compl.mpr mem
      rw [freq j off,m.supported.freq j off,mul_zero]

end Cyc22.LengthInterface.Erasure.Moving
end
