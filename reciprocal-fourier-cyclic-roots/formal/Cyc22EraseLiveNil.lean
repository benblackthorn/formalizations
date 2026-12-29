module

public import Cyc22EraseLiveLattice

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical

variable {L : Submodule ℤ ℂ} {z : ℂ} {f : ℂ → Key}

/-- Closure of the lattice under multiplication by the rotation parameter. -/
@[expose] def Turns (z : ℂ) (L : Submodule ℤ ℂ) : Prop := ∀ x ∈ L, z*x ∈ L

theorem Turns.power (t : Turns z L) {x : ℂ} (hx : x ∈ L) (k : ℕ) : z^k*x ∈ L := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact t _ ih

theorem Turns.lower (t : Turns z L) {x : ℂ} (hx : x ∈ L) : (z-1)*x ∈ L := by
  rw [sub_mul,one_mul]
  exact L.sub_mem (t x hx) hx

theorem annihilate (hz : z^11 = 1) (t : Turns z L) (m : Mark L f)
    (x : ℂ) (hx : x ∈ L) : f ((z-1)^11*x) = 0 := by
  let term (d : ℤ) (k : ℕ) := d • (z^k*x)
  have mem (d : ℤ) (k : ℕ) : term d k ∈ L := L.smul_mem d (t.power hx k)
  let y := (term (-1) 10 + term 5 9) + (term (-15) 8 + term 30 7) +
    (term (-42) 6 + term 42 5) + (term (-30) 4 + term 15 3) +
    (term (-5) 2 + term 1 1)
  have pair (a : ℤ) (b : ℕ) (c : ℤ) (d : ℕ) : term a b + term c d ∈ L :=
    L.add_mem (mem _ _) (mem _ _)
  have hy : y ∈ L :=
    L.add_mem (L.add_mem (L.add_mem (L.add_mem (pair (-1) 10 5 9) (pair (-15) 8 30 7))
        (pair (-42) 6 42 5)) (pair (-30) 4 15 3)) (pair (-5) 2 1 1)
  have eqn : (z-1)^11*x = (11 : ℤ) • y := by
    calc
      _ = (z^11-1)*x + (11 : ℤ) • y := by
        simp only [y,term,zsmul_eq_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_one]
        ring
      _ = _ := by rw [hz,sub_self,zero_mul,zero_add]
  rw [eqn, m.times _ hy, show ((11 : ℤ) : Key) = 0 by decide, zero_mul]

theorem descend (t : Turns z L) (n : ℕ) (m : Mark L f)
    (alive : ∃ x ∈ L, f x ≠ 0) (dead : ∀ x ∈ L, f ((z-1)^n*x) = 0) :
    ∃ g : ℂ → Key, Mark L g ∧ (∃ x ∈ L, g x ≠ 0) ∧ ∀ x ∈ L, g (z*x) = g x := by
  induction n generalizing f with
  | zero =>
    obtain ⟨x,hx,ne⟩ := alive
    exact (ne (by simpa using dead x hx)).elim
  | succ n ih =>
    by_cases stop : ∀ x ∈ L, f ((z-1)*x) = 0
    · refine ⟨f,m,alive,?_⟩
      intro x hx
      apply sub_eq_zero.mp
      have eqn : z*x-x = (z-1)*x := by rw [sub_mul,one_mul]
      rw [← m.sub (t x hx) hx, eqn]
      exact stop x hx
    · let g := fun x => f ((z-1)*x)
      have lowered : Mark L g := by
        refine ⟨by simp [g,m.zero],?_,?_⟩
        · intro x y hx hy
          simp only [g, mul_add]
          exact m.add (t.lower hx) (t.lower hy)
        · intro d x hx
          have eqn : (z-1)*(d • x) = d • ((z-1)*x) := by
            simp only [zsmul_eq_mul]; ring
          exact (congrArg f eqn).trans (m.times d (t.lower hx))
      apply ih (f := g) lowered
      · obtain ⟨x,bad⟩ := not_forall.mp stop
        obtain ⟨hx,ne⟩ := not_forall.mp bad
        exact ⟨x,hx,ne⟩
      · intro x hx
        change f ((z-1)*((z-1)^n*x)) = 0
        rw [← mul_assoc, ← pow_succ']
        exact dead x hx

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
