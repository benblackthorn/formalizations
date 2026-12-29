module

public import Cyc22EraseLiveNil
public import Mathlib.LinearAlgebra.Span.Defs

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical

variable {I : Type} {z : ℂ} {w : I → ℂ}

/-- Integer span of the input values rotated through eleven powers. -/
@[expose] def lattice (z : ℂ) (w : I → ℂ) : Submodule ℤ ℂ :=
  Submodule.span ℤ (Set.range fun p : Fin 11 × I => z^p.1.val * w p.2)

theorem basic (z : ℂ) (w : I → ℂ) (i : I) : w i ∈ lattice z w := by
  apply Submodule.subset_span
  exact ⟨(0,i), by change z^0*w i = w i; rw [pow_zero,one_mul]⟩

theorem closed (hz : z^11 = 1) (w : I → ℂ) : Turns z (lattice z w) := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => z*x ∈ lattice z w)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨k,i⟩,rfl⟩
    change z * (z^k.val * w i) ∈ lattice z w
    rw [← mul_assoc, ← pow_succ']
    by_cases h : k.val + 1 < 11
    · exact Submodule.subset_span (s := Set.range fun p : Fin 11 × I => z^p.1.val * w p.2)
        ⟨(⟨k.val+1,h⟩,i),rfl⟩
    · have e : k.val + 1 = 11 := le_antisymm k.isLt (Nat.le_of_not_lt h)
      rw [e,hz,one_mul]
      exact basic z w i
  · rw [mul_zero]
    exact (lattice z w).zero_mem
  · intro x y _ _ hx hy
    rw [mul_add]
    exact (lattice z w).add_mem hx hy
  · intro a x _ hx
    have eqn : z*(a • x) = a • (z*x) := by
      simp only [zsmul_eq_mul]; ring
    rw [eqn]
    exact (lattice z w).smul_mem a hx

/-- Rotation-invariant lattice mark detecting at least one generating value. -/
structure Shadow (z : ℂ) (w : I → ℂ) (f : ℂ → Key) : Prop where
  mark : Mark (lattice z w) f
  rotate : ∀ x ∈ lattice z w, ∀ d : ℕ, f (z^d*x) = f x
  detects : ∃ i, f (w i) ≠ 0

theorem shadow [Finite I] (hz : z^11 = 1) (nonzero : ∃ i, w i ≠ 0) :
    ∃ f : ℂ → Key, Shadow z w f := by
  have t := closed hz w
  let : Module.Finite ℤ (lattice z w) :=
    Module.Finite.span_of_finite ℤ
      (Set.finite_range (fun p : Fin 11 × I => z^p.1.val * w p.2))
  obtain ⟨i,hi⟩ := nonzero
  obtain ⟨g,m,started⟩ := mark_exists _ (basic z w i) hi
  obtain ⟨f,h,⟨y,hy,alive⟩,fixed⟩ := descend t 11 m started (annihilate hz t m)
  have uniform : ∀ x ∈ lattice z w, ∀ d : ℕ, f (z^d*x) = f x := by
    intro x hx d
    induction d with
    | zero => rw [pow_zero,one_mul]
    | succ d ih =>
      rw [pow_succ', mul_assoc, fixed _ (t.power hx d), ih]
  refine ⟨f,h,uniform,?_⟩
  by_contra missed
  apply alive
  refine Submodule.span_induction (p := fun u _ => f u = 0)
    ?_ h.zero ?_ ?_ hy
  · rintro _ ⟨⟨k,j⟩,rfl⟩
    change f (z^k.val*w j) = 0
    rw [uniform _ (basic z w j)]
    by_contra nz
    exact missed ⟨j,nz⟩
  · intro u v hu hv first second
    rw [h.add hu hv,first,second,add_zero]
  · intro a u hu killed
    rw [h.times a hu,killed,mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
