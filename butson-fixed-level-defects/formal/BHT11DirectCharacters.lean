module

public import BHT11DirectFourier

public section

noncomputable section
namespace BHT11Direct.Sectors

variable {q p r : ℕ} {ζ η : ℂ}

/-- Inner level residue and a Fourier word at a prime divisor of the level. -/
abbrev Slice (q p r : ℕ) := ZMod q × Word p r

/-- Character laws and faithfulness for both cyclic factors of the construction. -/
structure Characters (q p : ℕ) (ζ η : ℂ) : Prop where
  /-- The base root respects addition of level exponents and has modulus one. -/
  base : RootLaw q ζ
  /-- The clock root respects addition of prime exponents and has modulus one. -/
  clock : RootLaw p η
  /-- Different base residues give distinct phases. -/
  base_inj : Function.Injective (fun x : ZMod q => phase ζ x)
  /-- Different clock residues give distinct phases. -/
  clock_inj : Function.Injective (fun x : ZMod p => phase η x)

theorem dot_swap (v w : Word p r) : dot v w = dot w v := by
  unfold dot
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_add (v w x : Word p r) : dot (v+w) x = dot v x + dot w x := by
  simp only [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem dot_sub (v w x : Word p r) : dot (v-w) x = dot v x - dot w x := by
  simp only [dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem dot_neg (v x : Word p r) : dot (-v) x = -dot v x := by
  have h := dot_sub (0 : Word p r) v x
  rw [zero_sub,show dot (0 : Word p r) x = 0 by simp [dot],zero_sub] at h
  exact h

/-- Coordinate word with its only nonzero entry equal to one at the selected site. -/
def basisWord (i : Fin r) : Word p r := fun j => if j = i then 1 else 0

theorem dot_basis (v : Word p r) (i : Fin r) : dot v (basisWord i) = v i := by
  unfold dot
  rw [Finset.sum_eq_single i]
  · simp [basisWord]
  · intro j _ h
    simp [basisWord,h]
  · intro h
    exact (h (Finset.mem_univ _)).elim

namespace Characters

/-- Symmetric character pairing of two base residues via their product. -/
@[expose] def cyclic (χ : Characters q p ζ η) : Pairing (ZMod q) where
  pair a x := phase ζ (a*x)
  symmetric a x := congrArg (phase ζ) (mul_comm a x)
  zero x := by rw [zero_mul,χ.base.at_zero]
  plus a b x := by rw [add_mul,χ.base.plus]
  separates a h := by
    apply χ.base_inj
    change phase ζ a = phase ζ (0 : ZMod q)
    exact (congrArg (phase ζ) (mul_one a).symm).trans
      ((h 1).trans χ.base.at_zero.symm)

/-- Multiply the base character by the character of the two words' dot product. -/
@[expose] def slice (χ : Characters q p ζ η) (r : ℕ) : Pairing (Slice q p r) where
  pair a x := phase ζ (a.1*x.1) * phase η (dot a.2 x.2)
  symmetric a x := by rw [mul_comm a.1 x.1,dot_swap]
  zero x := by
    change phase ζ ((0 : ZMod q)*x.1) * phase η (dot (0 : Word p r) x.2) = 1
    rw [zero_mul,χ.base.at_zero,one_mul,show dot (0 : Word p r) x.2 = 0 by simp [dot],
      χ.clock.at_zero]
  plus a b x := by
    change phase ζ ((a.1+b.1)*x.1) * phase η (dot (a.2+b.2) x.2) = _
    rw [add_mul,dot_add,χ.base.plus,χ.clock.plus]
    ring
  separates := by
    rintro ⟨a,c⟩ h
    have e := h (1,0)
    change phase ζ (a*1) * phase η (dot c 0) = 1 at e
    rw [mul_one,show dot c 0 = 0 by simp [dot], χ.clock.at_zero,mul_one] at e
    refine Prod.ext (χ.base_inj (e.trans χ.base.at_zero.symm)) ?_
    funext i
    have k := h (0,basisWord i)
    change phase ζ (a*0) * phase η (dot c (basisWord i)) = 1 at k
    rw [mul_zero,χ.base.at_zero,one_mul,dot_basis] at k
    exact χ.clock_inj (k.trans χ.clock.at_zero.symm)

end Characters
end BHT11Direct.Sectors
