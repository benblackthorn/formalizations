module

public import Cyc22EraseLiveThreeHighest

public section

/- Each integer beam, including each overlap cofactor, has augmentation zero.
   Thus a flat stroke is literally zero, before any parity read. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Parity
open scoped BigOperators Classical
open First (Packet dot shift flat)

/-- Total integer coefficient sum of a packet. -/
@[expose] def weight (a : Packet) : ℤ := ∑ x : Axis, a x

theorem weight_add (a b : Packet) : weight (a+b) = weight a + weight b := by
  simp only [weight,Pi.add_apply,Finset.sum_add_distrib]

theorem weight_sub (a b : Packet) : weight (a-b) = weight a - weight b := by
  simp only [weight,Pi.sub_apply,Finset.sum_sub_distrib]

theorem weight_num (n : ℤ) (a : Packet) :
    weight (fun x => n * a x) = n * weight a := by
  simp only [weight,Finset.mul_sum]

theorem weight_shift (i : Axis) (a : Packet) : weight (shift i a) = weight a := by
  let e : Axis ≃ Axis := ⟨fun t => t-i, fun t => t+i,
    fun t => sub_add_cancel t i,fun t => add_sub_cancel_right t i⟩
  exact Fintype.sum_equiv e (shift i a) a (fun _ => rfl)

theorem weight_times (a b : Packet) : weight (times a b) = weight a * weight b := by
  unfold weight times
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  exact congrArg (fun v => a i * v) (weight_shift i b)

theorem weight_gather (S : Finset Axis) (g : Axis → Packet) :
    weight (gather S g) = ∑ x ∈ S, weight (g x) := by
  unfold weight gather
  rw [Finset.sum_comm]

theorem weight_dot (i : Axis) : weight (dot i) = 1 := by
  unfold weight dot
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro j _ h
    rw [ite_eq_right h]
  · simp

theorem weight_cross (p : Dyad) (i j : Axis) : weight (Triple.cross p i j) = 0 := by
  rw [Triple.cross,weight_sub,weight_dot,weight_dot,sub_self]

theorem weight_beam (p : Dyad) (t : Triad) (x : Axis) :
    weight (Triple.keyWave p t x) = 0 := by
  simp only [Triple.keyWave,weight_add,weight_shift,weight_cross,add_zero]

theorem weight_seed (p : Dyad) (t : Triad) (j : Axis) :
    weight (Triple.seed p t j) = 0 := by
  unfold Triple.seed
  by_cases e : j = t.1
  · rw [ite_eq_left e,weight_cross]
  rw [ite_eq_right e]
  by_cases f : j = t.2.1
  · rw [ite_eq_left f,weight_cross]
  rw [ite_eq_right f]
  by_cases g : j = t.2.2
  · rw [ite_eq_left g,weight_cross]
  rw [ite_eq_right g]
  simp [weight]

theorem exact_stroke {p r : Dyad} {t s : Triad} {M : Finset Axis}
    (z : flat (stroke p r t s M)) (x : Axis) : stroke p r t s M x = 0 := by
  have h : weight (stroke p r t s M) = 0 := by
    simp only [stroke,weight_sub,weight_num,weight_gather,weight_times,
      weight_beam,weight_seed,Finset.sum_const_zero,mul_zero,sub_zero]
  have eq : weight (stroke p r t s M) =
      ∑ _ : Axis, stroke p r t s M x := by
    apply Finset.sum_congr rfl
    intro j _
    exact (z j).trans (z x).symm
  rw [eq,Finset.sum_const,Finset.card_univ,
    show Fintype.card Axis = 11 by decide,nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem even_overlap {r : Dyad} {t s : Triad} {M : Finset Axis}
    (z : flat (stroke P r t s M)) (x : Axis) : trace r t s x % 2 = 0 := by
  have e := exact_stroke z x
  let a := gather M (fun i =>
    times (Triple.keyWave P t i) (Triple.keyWave (reverse r) s (-i)))
  change 2 * a x - 11 * trace r t s x = 0 at e
  have f := congrArg (fun w : ℤ => (w : ZMod 2)) e
  apply (bitZero _).mpr
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_zero,
    show ((2:ℤ) : ZMod 2) = 0 by decide,
    show ((11:ℤ) : ZMod 2) = 1 by decide, zero_mul, one_mul, zero_sub, neg_eq_zero] using f

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Parity
end
