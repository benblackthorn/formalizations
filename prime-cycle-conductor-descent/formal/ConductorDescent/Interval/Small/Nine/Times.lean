module

public import ConductorDescent.Interval.Small.Nine.Coarse
public import ConductorDescent.Interval.Small.Nine.Letters

/-!
# Returning from occurrence numbers to group elements
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}
variable {ξ : ℂ} {m : Fin 3} {C : Grid G m}
variable {s : Letters ξ A} (l : Layout (s.coords C)) (hm : m.val < 2)
/-- Translate the high coordinate independently within each fibre. -/
@[expose]
def reindex (r : Fin 3 → Fin 3) : Fin 3 × Fin 3 ≃ Fin 3 × Fin 3 where
  toFun p := (p.1, r p.1 + p.2)
  invFun p := (p.1, p.2 - r p.1)
  left_inv p := by simp
  right_inv p := by simp

namespace Layout

/-- Recover the actual times using the fibre origins and translation by occurrence zero. -/
@[expose]
def times : Fin 3 × Fin 3 ≃ G :=
  (reindex l.r).trans (C.cell.trans (Equiv.mulLeft (s.site 0)))

omit [Fintype G] in
theorem time_eq (i j : Fin 3) :
    l.times (i,j) = s.site 0 * C.cell (i,l.r i+j) := rfl

omit [Fintype G] in
theorem time_up (i j : Fin 3) :
    l.times (i,j) * C.cell (0,1) = l.times (i,j+1) := by
  rw [time_eq, time_eq, mul_assoc, C.up, add_assoc]

omit [Fintype G] in
theorem time_across (i j : Fin 3) (w : ℕ) :
    l.times (i,j) * C.cell (1,l.shift + Fin.ofNat 3 w) =
      l.times (i+1,Fin.ofNat 3 (j.val + coordinate m.val l.jump.val i.val + w)) := by
  have both (x : ℕ) : Fin.ofNat 3 (x+w) = Fin.ofNat 3 x + Fin.ofNat 3 w := by
    apply Fin.ext
    exact Nat.add_mod x w 3
  rw [time_eq, time_eq, mul_assoc, C.across, both]
  have e : Fin.ofNat 3 (j.val + coordinate m.val l.jump.val i.val) =
      j + Fin.ofNat 3 (coordinate m.val l.jump.val i.val) := (Fin.add_ofNat j _).symm
  rw [e]
  have e' : l.r i + j + (l.shift + Fin.ofNat 3 w) + carry m i =
      l.r i + l.shift + carry m i + (j + Fin.ofNat 3 w) := by abel
  rw [e', l.step]
  congr 2
  abel_nf

omit [Fintype G] in
theorem letterIndex (i : Fin 3) (j : ℕ) :
    (l.draw m hm s.n s.hn).ordered (loc l.b i.val j) =
      word s.n (s.coords C (i,l.r i + Fin.ofNat 3 j)).val :=
  congrArg (word s.n) (l.lookup i j)

omit [Fintype G] in
theorem point (i j : Fin 3) :
    s.site (s.coords C (i,l.r i + j)) = l.times (i,j) :=
  s.site.apply_symm_apply _

end Layout

end ConductorDescent.Interval.Small.NineSites
