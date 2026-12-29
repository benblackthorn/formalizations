module

public import Cyc22EraseLiveThreeCorner

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

/- Moments are over the same eleven keys. All factors of eleven disappear
   here only after the original integer coefficient relation is available. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
open scoped BigOperators Classical
open First (Packet dot shift flat)

/-- Power moment of an integer packet reduced modulo eleven. -/
@[expose] def m (k : ℕ) (a : Packet) : Axis := ∑ x : Axis, (a x : Axis) * x^k

theorem plus (k : ℕ) (a b : Packet) : m k (a+b) = m k a + m k b := by
  simp only [m,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]

theorem minus (k : ℕ) (a b : Packet) : m k (a-b) = m k a - m k b := by
  simp only [m,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]

theorem factor (k : ℕ) (n : ℤ) (a : Packet) :
    m k (fun t => n*a t) = (n:Axis) * m k a := by
  simp only [m,Int.cast_mul,mul_assoc,Finset.mul_sum]

theorem merge (k : ℕ) (S : Finset Axis) (a : Axis → Packet) :
    m k (gather S a) = ∑ x ∈ S, m k (a x) := by
  simp only [m,gather,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem atom (k : ℕ) (x y : Axis) : m k (shift x (dot y)) = (x+y)^k := by
  unfold m shift dot
  rw [Finset.sum_eq_single (x+y)]
  · rw [show x+y-x=y by ring,ite_eq_left rfl,Int.cast_one,one_mul]
  · intro j _ ne
    have h : j-x ≠ y := by
      intro eq
      apply ne
      rw [sub_eq_iff_eq_add.mp eq,add_comm]
    rw [ite_eq_right h,Int.cast_zero,zero_mul]
  · simp

theorem difference (k : ℕ) (x y z : Axis) :
    m k (shift x (dot y - dot z)) = (x+y)^k - (x+z)^k := by
  change m k (shift x (dot y) - shift x (dot z)) = _
  rw [minus,atom,atom]

/-- Bilinear evaluation of two packets against a two-variable function. -/
@[expose] def integral (a b : Packet) (g : Axis → Axis → Axis) : Axis :=
  ∑ x : Axis, ∑ y : Axis, ((a x:Axis)*(b y:Axis))*g x y

theorem product (k : ℕ) (a b : Packet) :
    m k (times a b) = integral a b (fun x y => (x+y)^k) := by
  unfold m times integral
  simp only [Int.cast_sum,Int.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let e : Axis ≃ Axis := {
    toFun := fun t => t-j
    invFun := fun t => j+t
    left_inv := fun t => by ring
    right_inv := fun t => by ring }
  apply Fintype.sum_equiv e
  intro t
  change (a j:Axis)*(b (t-j):Axis)*t^k = (a j:Axis)*(b (t-j):Axis)*(j+(t-j))^k
  rw [show j+(t-j)=t by ring]

theorem terms (a b : Packet) (g h : Axis → Axis → Axis) :
    integral a b (fun x y => g x y + h x y) = integral a b g + integral a b h := by
  simp only [integral,mul_add,Finset.sum_add_distrib]

theorem scalar (a b : Packet) (z : Axis) (g : Axis → Axis → Axis) :
    integral a b (fun x y => z*g x y) = z * integral a b g := by
  unfold integral
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem monomial (a b : Packet) (i j : ℕ) :
    integral a b (fun x y => x^i*y^j) = m i a * m j b := by
  unfold integral m
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem flatten (k : ℕ) (a : Packet) (z : flat a) (vanish : (∑ x : Axis, x^k) = 0) :
    m k a = 0 := by
  calc
    _ = (a 0 : Axis) * ∑ x : Axis, x^k := by
      unfold m
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [z x]
    _ = _ := by rw [vanish,mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
end
