module

public import Cyc22EraseSegrePencilTrace

public section

namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Pencil
open scoped BigOperators Classical
noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q : ℂ}

/-- Affine row charge associated with the origin pivot. -/
@[expose] def charge (s : R) (i : G) := 1 + s * algebraMap ℂ R (pivotZero.μ i)

theorem off_charge (s : R) (i : G) (ne : i ≠ 0) : charge s i = 1 + s := by
  have h : pivotZero.μ i = 1 := by
    change (1:ℂ) - (if i = 0 then 22 else 0) = 1
    rw [ite_eq_right ne,sub_zero]
  rw [charge,h,map_one,mul_one]

/- Recover the two inverse arrays separately.  No cancellation
   outside the indicated principal open occurs in this argument. -/
theorem extract (m : SegreFamily q R) (hg : m.g = 1)
    (mu : m.μ = pivotZero.μ) (nu : m.ν = pivotZero.ν)
    (b : G → R) (hb : ∀ i, b i * charge m.s i = 1) :
    ∃ U V W : G → R, PencilRows q m.s U V W ∧
      (∀ i j, U i * twist m.s V j = m.F i j) ∧
      ∀ i j, -(U i * W j) = m.H i j := by
  let U (i : G) := b 0 * m.F i 0
  let V (j : G) := b j * m.F 0 j
  let W (j : G) := -m.H 0 j
  have diag (i : G) : m.F i i = charge m.s i := by
    rw [m.time,hg,one_mul,mu,charge]
  have coord (i j : G) : U i * m.F 0 j = m.F i j := by
    rw [show U i = b 0 * m.F i 0 from rfl,mul_assoc,m.minor 0 0 i j,diag,
      ← mul_assoc,hb,one_mul]
  have mix (i j : G) : U i * m.H 0 j = m.H i j := by
    rw [show U i = b 0 * m.F i 0 from rfl,mul_assoc,m.mixed 0 0 i j,diag,
      ← mul_assoc,hb,one_mul]
  have D (j : G) : twist m.s V j = m.F 0 j := by
    change charge m.s j * (b j * m.F 0 j) = _
    rw [mul_left_comm,← mul_assoc,hb,one_mul]
  refine ⟨U,V,W,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · change b 0 * m.F 0 0 = 1
    rw [diag,hb]
  · intro i
    change U i * (b i * m.F 0 i) = 1
    rw [mul_left_comm,coord,diag,hb]
  · intro j
    change fwd q U j * (-m.H 0 j) = 1
    calc
      _ = -fwd q (fun i => m.H i j) j := by
        rw [mul_neg,fwd,fwd,Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc,mix]
      _ = 1 := by
        rw [m.freq,hg,nu,show pivotZero.ν j = 0 from rfl,map_zero,mul_zero,
          add_zero,one_mul,neg_neg]
  · intro i
    have neg : dual q W i.val = -dual q (m.H 0) i.val := by
      simp only [W,dual,mul_neg,Finset.sum_neg_distrib]
    rw [← twisted_off m.s V i.val i.property,D,neg]
    have h := congrArg (fun x => x - dual q (m.H 0) i.val) (m.annihilate 0 i.val)
    simpa only [add_sub_cancel_right,zero_sub] using h
  · intro i j
    rw [D,coord]
  · intro i j
    change -(U i * (-m.H 0 j)) = _
    rw [mul_neg,neg_neg,mix]

end
end Plane.Interior.Spread.Pencil
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
