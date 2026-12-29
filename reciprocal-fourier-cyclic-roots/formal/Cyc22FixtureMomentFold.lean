module

public import Cyc22PrimeField
public import Cyc22PrimitiveEleven

public section

/- Coefficient transfer through the actual ten-term integral basis.
No evaluation in residue fields of order 11 is asserted to be a
primitive eleventh root. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment

export Legendre.Kary.Signed.C22PrimeNewton (F)

variable {R : Type} [CommRing R]

/-- Difference of two readings with opposite first displacements. -/
@[expose] def pair (φ : F → R) (x y z n : F) : R :=
  φ (x-y+z*n) - φ (y-x+z*n)

/-- Cyclic sum of the three displaced pair differences. -/
@[expose] def cycleSum (φ : F → R) (x y z n : F) : R :=
  pair φ x y z n + pair φ y z x n + pair φ z x y n

/-- Double cyclic sum over the keys with the zero-site correction. -/
@[expose] def folded (φ : F → R) (δ : F → ℤ) (N : Finset F) (x y z : F) : R :=
  2*(∑ n ∈ N, cycleSum φ x y z n) -
  11*((δ z : R)*pair φ x y z 0 + (δ x : R)*pair φ y z x 0 +
      (δ y : R)*pair φ z x y 0)

/-- Power of the chosen root indexed by the field representative. -/
@[expose] def wave (W : R) (t : F) : R := W^t.val

private def digit (i : D) (t : F) : ℤ :=
  if t.val = 10 then -1 else if i.val = t.val then 1 else 0

private def dot (r : D → R) (c : D → ℤ) : R :=
  ∑ i, r i * (c i : R)

private def synth (r : D → R) (t : F) : R := dot r (fun i => digit i t)

private theorem dot_sub (r : D → R) (f g : D → ℤ) :
    dot r (fun i => f i - g i) = dot r f - dot r g := by
  simp only [dot,Int.cast_sub,mul_sub,Finset.sum_sub_distrib]

private theorem dot_add (r : D → R) (f g : D → ℤ) :
    dot r (fun i => f i + g i) = dot r f + dot r g := by
  simp only [dot,Int.cast_add,mul_add,Finset.sum_add_distrib]

private theorem dot_mul (r : D → R) (a : ℤ) (f : D → ℤ) :
    dot r (fun i => a * f i) = (a:R) * dot r f := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul]
  ring

private theorem dot_sum (r : D → R) (S : Finset F) (f : F → D → ℤ) :
    dot r (fun i => ∑ n ∈ S, f n i) = ∑ n ∈ S, dot r (f n) := by
  simp only [dot,Int.cast_sum,Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem dot_fold (r : D → R) (δ : F → ℤ) (N : Finset F) (x y z : F) :
    dot r (fun i => folded (digit i) δ N x y z) = folded (synth r) δ N x y z := by
  unfold folded cycleSum pair synth
  simp [dot_sub,dot_mul,dot_add,dot_sum]

private theorem synth_eq (f : ℕ → R) (zero : (∑ i : D, f i.val) + f 10 = 0) :
    synth (fun i => f i.val) = fun t => f t.val := by
  funext t
  unfold synth dot
  by_cases h : t.val=10
  · have k : ∀ i : D, digit i t = -1 := by intro i; simp [digit,h]
    simp only [k,Int.cast_neg,Int.cast_one,mul_neg,mul_one,Finset.sum_neg_distrib,h]
    calc
      _ = -(∑ i : D, f i.val) + ((∑ i : D, f i.val)+f 10) := by rw [zero,add_zero]
      _ = _ := by ring
  · have cap : ∀ a : F, a.val < 11 := by decide
    let k : D := ⟨t.val,by have := cap t; omega⟩
    rw [Finset.sum_eq_single k]
    · have g : digit k t = 1 := by simp [digit,h,k]
      simp only [g,Int.cast_one,mul_one]
      rfl
    · intro i _ ne
      have bad : i.val ≠ t.val := fun eq => ne (Fin.ext eq)
      simp [digit,h,bad]
    · intro hm
      exact (hm (Finset.mem_univ k)).elim

/-- First an integral coefficient assertion in characteristic zero;
only afterwards may the receiving ring have characteristic 11. -/
theorem transfer {K : Type} [Field K] [CharZero K] {W : K}
    (hw : IsPrimitiveRoot W 11) (δ : F → ℤ) (N : Finset F) (x y z : F)
    (vanish : folded (wave W) δ N x y z = 0)
    (f : ℕ → R) (zero : (∑ i : D, f i.val) + f 10 = 0) :
    folded (fun t => f t.val) δ N x y z = 0 := by
  obtain ⟨hg,hi⟩ := primitive_data hw
  let c : D → ℤ := fun i => folded (digit i) δ N x y z
  have relation : dot (fun i : D => W^i.val) c = 0 := by
    unfold c
    rw [dot_fold,synth_eq (fun t => W^t) hg]
    exact vanish
  have eq : ∀ i, c i = 0 := hi c relation
  rw [← synth_eq f zero,← dot_fold]
  change dot (fun i : D => f i.val) c = 0
  simp [dot,eq]

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
