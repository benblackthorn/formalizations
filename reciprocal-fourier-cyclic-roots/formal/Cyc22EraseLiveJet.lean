module

public import Cyc22EraseLiveUniform

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical

variable {I : Type} {z : ℂ} {w : I → ℂ}

/-- Lattice shadow equipped with a second mark satisfying the rotation shear law. -/
structure Jet (z : ℂ) (w : I → ℂ) (f g : ℂ → Key) : Prop where
  plain : Shadow z w f
  next : Mark (lattice z w) g
  shear : ∀ x ∈ lattice z w, ∀ d : ℕ, g (z^d*x) = g x + (d : Key)*f x

theorem jet [Finite I] (hz : z^11 = 1) (ne : z ≠ 1) (nz : ∃ i, w i ≠ 0) :
    ∃ f g, Jet z w f g := by
  let L := lattice z w
  let : Module.Finite ℤ L :=
    Module.Finite.span_of_finite ℤ
      (Set.finite_range (fun p : Fin 11 × I => z^p.1.val * w p.2))
  have t : Turns z L := closed hz w
  obtain ⟨u,firstMark⟩ := shadow hz nz
  obtain ⟨i,hi⟩ := firstMark.detects
  have inv (x : ℂ) (hx : x ∈ L) : u (z*x) = u x := by
    simpa only [pow_one] using firstMark.rotate x hx 1
  have nondiv := ninth t hz ne firstMark.mark inv (basic z w i) hi
  obtain ⟨p,m,detected⟩ := mark_at L (t.minus_one.power (basic z w i) 9) nondiv
  let f := fun x => p ((z-1)^9*x)
  let g := fun x => p ((z-1)^8*x)
  have step (x : ℂ) (hx : x ∈ L) (d : ℕ) :
      p ((z-1)^d*(z*x)) = p ((z-1)^d*x) + p ((z-1)^(d+1)*x) := by
    rw [← m.add (t.minus_one.power hx d) (t.minus_one.power hx (d+1))]
    apply congrArg p
    rw [pow_succ]
    ring
  have fixed (x : ℂ) (hx : x ∈ L) : f (z*x) = f x := by
    obtain ⟨v,hv,eqn⟩ := tenth t hz ne hx
    dsimp only [f]
    rw [step x hx 9,show (9 : ℕ)+1 = 10 by decide,eqn,
      m.times _ (L.add_mem hx (t.lower hv)),show ((-11 : ℤ) : Key) = 0 by decide,
      zero_mul,add_zero]
  have stable (x : ℂ) (hx : x ∈ L) (d : ℕ) : f (z^d*x) = f x := by
    induction d with
    | zero => rw [pow_zero,one_mul]
    | succ d ih => rw [pow_succ',mul_assoc,fixed _ (t.power hx d),ih]
  refine ⟨f,g,⟨m.along t 9,stable,⟨i,detected⟩⟩,m.along t 8,?_⟩
  intro x hx d
  induction d with
  | zero => rw [pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero]
  | succ d ih =>
    have tilt (y : ℂ) (hy : y ∈ L) : g (z*y) = g y + f y := step y hy 8
    rw [pow_succ',mul_assoc,tilt _ (t.power hx d),stable x hx d,ih,Nat.cast_succ]
    ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
