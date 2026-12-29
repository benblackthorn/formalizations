module

public import Cyc22EraseLiveThreeSocket

public section

/- Retain both deleted-coordinate and inserted-coordinate guards from
   the original h,w,H=Fh,W=Fw. Neither nonzero family follows from rank. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Probe
open scoped BigOperators Classical

variable {q : ℂ} {h w : G → ℂ} {R C : Finset G} {t s : Triad}

theorem right_view (hq : IsPrimitiveRoot q 22) (line : Lines q R C h w)
    (seats : Seats R C) (small : (doubled R).card ≤ 1)
    (it : short C = Triple.triple t) (js : holes C = Triple.triple s) :
    View q false R t s (hi w) (lo (wave q w)) (fun j => 11 * lo w j)
      (tip R (lo (wave q w) 1)) := by
  constructor
  · intro j
    rw [← it]
    simp only [hi,line.2.1 (od j),short,Finset.mem_filter,Finset.mem_univ,true_and]
  · intro j
    rw [← js,no_zero (show (11:ℂ) ≠ 0 by norm_num)]
    simp [lo,line.2.1 (ev j),holes]
  · intro x
    change wave q w (ev x) ≠ 0 ↔ ev x ∉ R
    rw [line.2.2.2 (ev x),Finset.mem_compl]
  · intro x
    change wave q w (ev x) - 2 * beam q (hi w) x ≠ 0 ↔ od x ∉ R
    have a : wave q w (ev x) - 2 * beam q (hi w) x = wave q w (od x) := by
      rw [even_wave hq,odd_wave hq]
      ring
    rw [a,line.2.2.2 (od x),Finset.mem_compl]
  · exact right_slots hq line seats small
  · intro j
    change 11 * lo w j = beam q (lo (wave q w)) (-j) - 11*hi w j
    rw [inverse_even hq]
    ring
  · intro u
    exact on_P hq line (x := 0) (by rw [(seats.pivot u).1]; simp)
  · intro u
    rw [tip,ite_eq_right u]

theorem left_read (hq : IsPrimitiveRoot q 22) (h : G → ℂ) (j : Axis) :
    (-11:ℂ) * hi (wave q h) j =
      beam q (fun x => 22 * hi h x) (-(hand true j)) - 11 * lo (wave q h) j := by
  have a : beam q (fun x => 22 * hi h x) j = 22 * beam q (hi h) j := by
    unfold beam
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  change (-11:ℂ) * wave q h (od j) =
    beam q (fun x => 22 * hi h x) (-(-j)) - 11 * wave q h (ev j)
  rw [neg_neg,a,even_wave hq,odd_wave hq]
  ring

theorem left_view (hq : IsPrimitiveRoot q 22) (line : Lines q R C h w)
    (seats : Seats R C) (small : (doubled R).card ≤ 1)
    (it : short C = Triple.triple t) (js : holes C = Triple.triple s) :
    View q true R s t (lo (wave q h)) (fun x => 22 * hi h x)
      (fun j => -11 * hi (wave q h) j) (tip R (22 * hi h 0)) := by
  constructor
  · intro j
    rw [← js]
    simp [lo,line.2.2.1 (ev j),holes]
  · intro j
    rw [← it,no_zero (show (-11:ℂ) ≠ 0 by norm_num)]
    simp [hi,line.2.2.1 (od j),short]
  · intro x
    change (22:ℂ) * h (od x) ≠ 0 ↔ od x ∈ R
    rw [no_zero (show (22:ℂ) ≠ 0 by norm_num),line.1 (od x)]
  · intro x
    change (22:ℂ) * hi h x - 2 * beam q (lo (wave q h)) (-x) ≠ 0 ↔ ev x ∈ R
    have a : (22:ℂ) * hi h x - 2 * beam q (lo (wave q h)) (-x) =
        (-22:ℂ) * h (ev x) := by
      rw [inverse_even hq]
      unfold lo
      ring
    rw [a,no_zero (show (-22:ℂ) ≠ 0 by norm_num),line.1 (ev x)]
  · exact left_slots hq line seats small
  · exact left_read hq h
  · intro u
    exact on_Q hq line (x := 1) (by rw [(seats.pivot u).2]; simp)
  · intro u
    rw [tip,ite_eq_right u]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Probe
end
