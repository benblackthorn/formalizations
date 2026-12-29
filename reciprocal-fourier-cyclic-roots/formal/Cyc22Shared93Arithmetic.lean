module

public import Cyc22Shared93Phase
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open scoped BigOperators

namespace Cyc22.Shared93.Jet

/-- Integer coefficient vector on the eleven residues for the shared jet calculation. -/
abbrev Coeff := Key → ℤ

/-- Pairing of integer coefficients with a ring-valued test function. -/
@[expose] def mass {R : Type} [CommRing R] (c : Coeff) (f : Key → R) : R :=
  ∑ i : Key, f i * (c i : R)

/-- Pairing of the coefficient vector with the shared character. -/
@[expose] noncomputable def ev (q : ℂ) (c : Coeff) : ℂ := mass c (W q)
/-- Sum of the coefficients in the target ring. -/
@[expose] def aug (c : Coeff) : Key := mass c (fun _ => 1)
/-- Shared jet vector with one unit mass at the selected residue. -/
@[expose] def pulse (a : Key) : Coeff := fun i => if i = a then 1 else 0
/-- Integer multiple of a shared jet vector. -/
@[expose] def scale (b : ℤ) (c : Coeff) : Coeff := fun i => b*c i
/-- Cyclic convolution of two shared jet vectors. -/
@[expose] def times (c d : Coeff) : Coeff := fun t => ∑ i : Key, c i * d (t-i)

variable {R : Type} [CommRing R]

theorem mass_sub (c d : Coeff) (f : Key → R) :
    mass (c-d) f = mass c f - mass d f := by
  simp only [mass, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

theorem mass_pulse (a : Key) (f : Key → R) : mass (pulse a) f = f a := by
  calc
    _ = ∑ i : Key, if i = a then f i else 0 := by
      unfold mass
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = a <;> simp [pulse, h]
    _ = _ := by simp

theorem mass_scale (b : ℤ) (c : Coeff) (f : Key → R) :
    mass (scale b c) f = (b:R) * mass c f := by
  simp only [mass, scale, Int.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem mass_sum {I : Type} (s : Finset I) (c : I → Coeff) (f : Key → R) :
    mass (fun t => ∑ i ∈ s, c i t) f = ∑ i ∈ s, mass (c i) f := by
  simp only [mass, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem mass_times (c d : Coeff) (f : Key → R) :
    mass (times c d) f = ∑ i : Key, ∑ j : Key, f (i+j) * (c i : R) * (d j : R) := by
  simp only [mass, times, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let shift : Key ≃ Key :=
    { toFun := fun j => j+i, invFun := fun j => j-i
      left_inv := by intro j; simp
      right_inv := by intro j; simp }
  have h := shift.sum_comp (fun t => f t * ((c i : R) * (d (t-i) : R)))
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  change f (j+i) * ((c i : R) * (d (j+i-i) : R)) = _
  rw [add_sub_cancel_right, add_comm j i]
  ring

theorem ev_times {q : ℂ} (hq : IsPrimitiveRoot q 22) (c d : Coeff) :
    ev q (times c d) = ev q c * ev q d := by
  unfold ev
  rw [mass_times]
  unfold mass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [W_add hq]
  ring

theorem aug_times (c d : Coeff) : aug (times c d) = aug c * aug d := by
  unfold aug
  rw [mass_times]
  unfold mass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Cyc22.Shared93.Jet
