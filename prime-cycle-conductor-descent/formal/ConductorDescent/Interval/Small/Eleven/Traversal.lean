module

public import ConductorDescent.Interval.Small.Eleven.Join

/-!
# Coverage of the five-entry check
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {D : ℕ}


/-- Validity and coverage of the integer tests excluding nonzero five-entry words. -/
structure Tested (D : ℕ) (c R : Data) (P : Pairs) (T : Trials D) : Prop where
  lines : (List.range D).all (lineCheck D c) = true
  dots : (List.range 11).all (dotCheck D c R) = true
  lookup : pairCheck D R P = true
  tests : (List.range (D+1)).all (scan D R P T) = true
  units : ∀ t ∈ T, t.1 ≠ 0 ∧ t.2.val.Coprime D

variable {c R : Data} {P : Pairs} {T : Trials D}

theorem Tested.complete (ok : Tested D c R P T) (x y z u v : Option (Fin D))
    (sum : lineValue D R (index D x) + lineValue D R (index D y) +
      lineValue D R (index D z) + lineValue D R (index D u) + lineValue D R (index D v) = 0) :
    (x = none ∧ y = none ∧ z = none ∧ u = none ∧ v = none) ∨
      ∃ p ∈ T, violation D R (index D x) (index D y) (index D z) (index D u) (index D v)
        p.1 p.2 = true := by
  have pair := List.all_eq_true.mp (List.all_eq_true.mp ok.lookup _ (mem x)) _ (mem y)
  have eq : lineValue D R (index D x) + lineValue D R (index D y) =
      -(lineValue D R (index D z) + lineValue D R (index D u) + lineValue D R (index D v)) :=
    by omega
  rw [eq] at pair
  have test := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp ok.tests _ (mem z)) _ (mem u)) _ (mem v)
  have result := List.all_eq_true.mp test _ (List.contains_iff_mem.mp pair)
  simpa only [testFive,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,at_end,and_assoc,
    List.any_eq_true] using result

theorem Tested.balanced (ok : Tested D c R P T) : Balanced (grid D c) :=
  ElevenSites.balanced c fun j hj => List.all_eq_true.mp ok.lines j (List.mem_range.mpr hj)

theorem Tested.dots_eq (ok : Tested D c R P T) (s : Fin 11) (d : Fin D) :
    kernel (grid D c) s d = R s d :=
  dot_eq c R (fun i hi => List.all_eq_true.mp ok.dots i (List.mem_range.mpr hi)) s d

theorem Tested.entry (ok : Tested D c R P T) (a : Fin 11) (b : Fin D) (o : Option (Fin D)) :
    sample (grid D c) a b o = value D R a b (index D o) := by
  cases o with
  | none => simp [index,value,sample]
  | some d => simp only [index,value,ite_eq_right d.isLt.ne,sample,ok.dots_eq,
      Fin.val_mul,Nat.mod_eq_of_lt a.isLt]

theorem value_mod (D : ℕ) (R : Data) (a b i : ℕ) :
    value D R (a%11) b i = value D R a b i := by simp [value]

theorem Tested.multiple (ok : Tested D c R P T) (a m : Fin 11)
    (b : Fin D) (o : Option (Fin D)) :
    sample (grid D c) (a*m) b o = value D R (a.val*m.val) b (index D o) := by
  rw [ok.entry,Fin.val_mul,value_mod]

end ConductorDescent.Interval.Small.ElevenSites
