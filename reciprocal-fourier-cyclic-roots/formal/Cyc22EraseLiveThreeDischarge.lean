module

import Cyc22EraseLiveArm
public import Cyc22EraseLiveThreeSpokesOne

public section

/- Recover the two-by-two relation from all three original zeroes, never
   taking a quotient by a Fourier minor or an assumed auxiliary rank. -/
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
  renaming chi_zero → axis_zero
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Lifts
open scoped BigOperators Classical
open First (value)
open Probe Split.Dyad

variable {q : ℂ} {R : Finset G} {t s : Triad}
  {f B D : Axis → ℂ} {b : ℂ}

theorem spoke (hq : IsPrimitiveRoot q 22) (st : Separate t)
    (w : View q false R t s f B D b) (j : Axis) (jj : j ∈ Triple.triple s) :
    turn q (alone R) j t.1*f t.1 + turn q (alone R) j t.2.1*f t.2.1 +
      turn q (alone R) j t.2.2*f t.2.2 = -b := by
  obtain ⟨out,zero⟩ := Half.basic w
  have e := Probe.read_raw hq w.slots w.readout j
  rw [zero j jj,three q st out] at e
  have phase : chi q j * chi q (-(hand false j)*slot false) = 1 := by
    change chi q j * chi q (-j*1)=1
    rw [mul_one,cancel_spin hq]
  unfold turn
  calc
    _ = chi q j * (act q f (raw false (alone R) j) +
        chi q (-(hand false j)*slot false) * b) -
        (chi q j * chi q (-(hand false j)*slot false))*b := by rw [three q st out]; ring
    _ = _ := by rw [three q st out,← e,phase]; ring

theorem kill_strip (hq : IsPrimitiveRoot q 22) (st : Separate t)
    (w : View q false R t s f B D b) (v1 : (doubled R).card = 1) :
    strip t s (rectangleDiff t s (turn q (alone R))) = 0 := by
  let F := turn q (alone R)
  let D' := rectangleDiff t s F
  have tot : f t.1 + f t.2.1 + f t.2.2 = 0 := by
    have h := w.last v1
    rw [core,← act_ray,three q st (Half.basic w).1] at h
    simpa only [ray,single,hand,other,ite_false,Bool.false_eq_true,zero_mul,
      axis_zero,one_mul] using h
  have x (j : Axis) (jj : j ∈ Triple.triple s) :
      D' j t.2.1*f t.2.1 + D' j t.2.2*f t.2.2 = 0 := by
    calc
      _ = (F j t.1*f t.1 + F j t.2.1*f t.2.1 + F j t.2.2*f t.2.2) -
        (F s.1 t.1*f t.1 + F s.1 t.2.1*f t.2.1 + F s.1 t.2.2*f t.2.2) -
        (F j t.1-F s.1 t.1)*(f t.1 + f t.2.1 + f t.2.2) := by
          simp only [D',rectangleDiff]; ring
      _ = 0 := by
        unfold F
        rw [spoke hq st w j jj,spoke hq st w s.1 (by simp [Triple.triple]),tot]
        ring
  have nz := (w.input t.2.1).mpr (by simp [Triple.triple])
  apply mul_right_cancel₀ nz
  rw [zero_mul]
  change strip t s D' * f t.2.1 = 0
  calc
    _ = D' s.2.2 t.2.2 * (D' s.2.1 t.2.1*f t.2.1 + D' s.2.1 t.2.2*f t.2.2) -
        D' s.2.1 t.2.2 * (D' s.2.2 t.2.1*f t.2.1 + D' s.2.2 t.2.2*f t.2.2) := by
          unfold strip; ring
    _ = 0 := by rw [x s.2.1 (by simp [Triple.triple]),x s.2.2 (by simp [Triple.triple])]; ring

theorem restricted (hq : IsPrimitiveRoot q 22) (st : Separate t)
    (w : View q false R t s f B D b) (v1 : (doubled R).card = 1) :
    ∀ n : ℕ, Moment.m n (frame (alone R) t s) = 0 := by
  let M := alone R
  let K := combine M (turnBend q s.1) (bend q t.1)
  let a := pair_entry hq M t s
  have e := ((a s.2.1 t.2.1).prod hq (a s.2.2 t.2.2)).minus
    ((a s.2.1 t.2.2).prod hq (a s.2.2 t.2.1))
  change Tag q (strip t s (rectangleDiff t s (turn q (alone R))))
    (strip t s (fun j i => 2*K j i))
    (strip t s (fun j i => -11*rectangleDiff t s pin j i)) (0*0-0*0) at e
  have pay : strip t s (fun j i => 2*K j i) = ((2:ℤ):ℂ)*value q (frame M t s) := by
    rw [ordered_frame hq]
    simp only [strip,K]
    norm_num; ring
  rw [kill_strip hq st w v1,pay] at e
  refine harvest hq e ?_ (by decide) ?_
  · simp only [frame,blade,Parity.weight_gather,Parity.weight_times,Parity.weight_beam,
      zero_mul,Finset.sum_const_zero]
  exact ⟨strip t s (rectangleDiff t s pin),by unfold strip; ring⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Lifts
end
