module

public import Cyc22EraseLiveThreeLifts

public section

/- In either orientation, equality of complex evaluations yields a flat
   packet. An augmentation divisible by 121 forces the flat value to be
   divisible by eleven, even when the two supports meet. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Lifts
open scoped BigOperators Classical
open First (Packet value flat)
open Parity (weight weight_num weight_add)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {q : ℂ} {n u v : ℤ} {a : Packet}

theorem harvest (hq : IsPrimitiveRoot q 22)
    (h : Tag q 0 ((n:ℂ) * value q a) u v)
    (weight0 : weight a = 0) (unit : (n:Axis) ≠ 0) (big : ∃ k : ℤ, u-v=121*k) :
    ∀ j : ℕ, Moment.m j a = 0 := by
  obtain ⟨_,b,_,_,e,r⟩ := h
  obtain ⟨k,hk⟩ := big
  let p : Packet := (fun i => n*a i) + (fun i => 11*b i)
  have bright : flat p := by
    apply (First.value_zero hq _).mp
    rw [show p = (fun i => n*a i) + (fun i => 11*b i) by rfl,add,scale,scale]
    rw [show ((11:ℤ):ℂ) = 11 by norm_num]
    exact e.symm
  have w : weight p = 121*k := by
    simp only [p,weight_add,weight_num,weight0,mul_zero,zero_add]
    rw [r, add_comm v, add_sub_cancel_right] at hk
    exact hk
  have kill (x : Axis) : (a x : Axis) = 0 := by
    have h' : weight p = ∑ _ : Axis, p x := by
      apply Finset.sum_congr rfl
      intro j _
      exact (bright j).trans (bright x).symm
    rw [w,Finset.sum_const,Finset.card_univ,
      show Fintype.card Axis = 11 by decide,nsmul_eq_mul] at h'
    have z : p x = 11*k := by
      norm_num at h'
      linarith only [h']
    change n*a x+11*b x = 11*k at z
    have z' : (n:Axis)*(a x:Axis)+(11:Axis)*(b x:Axis) = (11:Axis)*(k:Axis) := by
      have h'' := congrArg (Int.cast : ℤ → Axis) z
      simpa only [Int.cast_add,Int.cast_mul,show ((11:ℤ):Axis) = 11 by decide] using h''
    rw [show (11:Axis)=0 by decide,zero_mul,zero_mul,add_zero] at z'
    exact (mul_eq_zero.mp z').resolve_left unit
  intro j
  simp only [Moment.m,kill,zero_mul,Finset.sum_const_zero]

/-- Three by three determinant on two ordered triads. -/
@[expose] def minor {R : Type} [CommRing R] (t s : Triad) (c : Axis → Axis → R) :=
  c s.2.2 t.1 * (c s.1 t.2.1*c s.2.1 t.2.2 - c s.1 t.2.2*c s.2.1 t.2.1) +
  c s.2.2 t.2.1 * (c s.1 t.2.2*c s.2.1 t.1 - c s.1 t.1*c s.2.1 t.2.2) +
  c s.2.2 t.2.2 * (c s.1 t.1*c s.2.1 t.2.1 - c s.1 t.2.1*c s.2.1 t.1)

theorem minor_tag (hq : IsPrimitiveRoot q 22) (t s : Triad)
    {x y : Axis → Axis → ℂ} {U V : Axis → Axis → ℤ}
    (h : ∀ j i, Tag q (x j i) (y j i) (U j i) (V j i)) :
    Tag q (minor t s x) (minor t s y) (minor t s U) (minor t s V) := by
  have pair (i j : Axis) :=
    ((h s.1 i).prod hq (h s.2.1 j)).minus ((h s.1 j).prod hq (h s.2.1 i))
  exact (((h s.2.2 t.1).prod hq (pair t.2.1 t.2.2)).plus
    ((h s.2.2 t.2.1).prod hq (pair t.2.2 t.1))).plus
    ((h s.2.2 t.2.2).prod hq (pair t.1 t.2.1))

theorem minor_big (t s : Triad) (a : ℤ) (l : Axis → Axis → ℤ) :
    ∃ k : ℤ, minor t s (fun j i => a-11*l j i) - minor t s (fun _ _ => a) = 121*k := by
  let row (j i : Axis) := l j i - l s.1 i
  let b (i : Axis) := a-11*l s.1 i
  refine ⟨row s.2.2 t.1*(b t.2.1*row s.2.1 t.2.2-b t.2.2*row s.2.1 t.2.1) +
    row s.2.2 t.2.1*(b t.2.2*row s.2.1 t.1-b t.1*row s.2.1 t.2.2) +
    row s.2.2 t.2.2*(b t.1*row s.2.1 t.2.1-b t.2.1*row s.2.1 t.1),?_⟩
  simp only [minor,b,row]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Lifts
end
