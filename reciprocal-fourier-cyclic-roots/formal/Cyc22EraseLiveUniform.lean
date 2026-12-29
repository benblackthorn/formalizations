module

public import Cyc22EraseLiveSeparate

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical

variable {L : Submodule ℤ ℂ} {z : ℂ} {f : ℂ → Key}

theorem Turns.minus_one (t : Turns z L) : Turns (z-1) L :=
  fun _ hx => t.lower hx

theorem tenth (t : Turns z L) (hz : z^11 = 1) (ne : z ≠ 1) {x : ℂ} (hx : x ∈ L) :
    ∃ y ∈ L, (z-1)^10*x = (-11 : ℤ) • (x+(z-1)*y) := by
  let piece (a : ℤ) (k : ℕ) := a • ((z-1)^k*x)
  have here (a : ℤ) (k : ℕ) : piece a k ∈ L :=
    L.smul_mem a (t.minus_one.power hx k)
  let y := (piece 5 0 + piece 15 1) + (piece 30 2 + piece 42 3) +
    (piece 42 4 + piece 30 5) + (piece 15 6 + piece 5 7) + piece 1 8
  have both (a : ℤ) (b : ℕ) (c : ℤ) (d : ℕ) : piece a b + piece c d ∈ L :=
    L.add_mem (here _ _) (here _ _)
  refine ⟨y,L.add_mem (L.add_mem (L.add_mem (L.add_mem (both 5 0 15 1) (both 30 2 42 3))
    (both 42 4 30 5)) (both 15 6 5 7)) (here 1 8),?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  calc
    _ = (z^11-1)*x + (z-1)*((-11 : ℤ) • (x+(z-1)*y)) := by
      simp only [y,piece,zsmul_eq_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_one]
      ring
    _ = _ := by rw [hz,sub_self,zero_mul,zero_add]

theorem ninth (t : Turns z L) (hz : z^11 = 1) (ne : z ≠ 1) (m : Mark L f)
    (fixed : ∀ y ∈ L, f (z*y) = f y)
    {x : ℂ} (hx : x ∈ L) (detected : f x ≠ 0) :
    ∀ v ∈ L, (z-1)^9*x ≠ (11 : ℤ) • v := by
  intro v hv e
  obtain ⟨y,hy,eqn⟩ := tenth t hz ne hx
  have solve : x = (z-1)*(-(v+y)) := by
    apply mul_left_cancel₀ (show (11 : ℂ) ≠ 0 by simp)
    calc
      _ = -((-11 : ℤ) • (x+(z-1)*y)) + (z-1)*((11 : ℤ) • v) +
          (11 : ℂ)*((z-1)*(-(v+y))) := by
            simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat]
            ring
      _ = _ := by rw [← eqn,← e]; ring
  have mem := L.neg_mem (L.add_mem hv hy)
  apply detected
  rw [solve,sub_mul,one_mul,m.sub (t _ mem) mem,fixed _ mem,sub_self]

theorem Mark.along (m : Mark L f) (t : Turns z L) (d : ℕ) :
    Mark L (fun x => f ((z-1)^d*x)) := by
  refine ⟨by simp [m.zero],?_,?_⟩
  · intro x y hx hy
    rw [mul_add]
    exact m.add (t.minus_one.power hx d) (t.minus_one.power hy d)
  · intro a x hx
    have eqn : (z-1)^d*(a • x) = a • ((z-1)^d*x) := by simp only [zsmul_eq_mul]; ring
    exact (congrArg f eqn).trans (m.times a (t.minus_one.power hx d))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
