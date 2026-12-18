module

public import ConductorDescent.Interval.Small.Eleven.Half

/-!
# Exact checks of the frequency and correlation tables
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
open scoped Fin.CommRing

variable {D : ℕ} [NeZero D]


/-- Integer table indexed by a time and an exponent, or by shifts of those indices. -/
abbrev Data := ℕ → ℕ → ℤ

/-- Sum the first n values of the integer function, starting at index zero. -/
@[expose]
def totalInt : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => totalInt n f + f n

theorem total_eq (n : ℕ) (f : ℕ → ℤ) :
    totalInt n f = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [totalInt]
  | succ n ih => rw [totalInt,ih,sum_range_succ]

/-- Restrict the coefficient table to eleven sites and D exponent classes. -/
@[expose]
def grid (D : ℕ) (c : Data) : Grid D := fun x i => c x i

/-- Correlation of the integer grid with its translate by s sites and d exponents. -/
@[expose]
def rawInner (D : ℕ) (c : Data) (s d : ℕ) :=
  totalInt 11 fun x => totalInt D fun i => c x i * c ((x+s)%11) ((i+d)%D)

/-- Check every exponent shift in the correlation table at time shift s. -/
@[expose]
def dotCheck (D : ℕ) (c R : Data) (s : ℕ) : Bool :=
  (List.range D).all fun d => rawInner D c s d == R s d

omit [NeZero D] in
theorem dot_eq (c R : Data) (checks : ∀ s < 11, dotCheck D c R s = true)
    (s : Fin 11) (d : Fin D) : kernel (grid D c) s d = R s d := by
  have eq := List.all_eq_true.mp (checks s s.isLt) d (List.mem_range.mpr d.isLt)
  simp only [beq_iff_eq,rawInner,total_eq] at eq
  simp only [kernel,innerSum,grid,Fin.val_add]
  exact eq

/-- For a nonunit j, check zero row sums on each fibre of multiplication by j. -/
@[expose]
def lineCheck (D : ℕ) (c : Data) (j : ℕ) : Bool :=
  decide (j.Coprime D) || (List.range 11).all fun x => (List.range D).all fun l =>
    (totalInt D fun i => if i*j%D = l then c x i else 0) == 0

omit [NeZero D] in
theorem balanced (c : Data) (checks : ∀ j < D, lineCheck D c j = true) :
    Balanced (grid D c) := by
  intro j bad x l
  have ok := checks j j.isLt
  simp only [lineCheck,bad,decide_false,Bool.false_or] at ok
  have z := List.all_eq_true.mp (List.all_eq_true.mp ok x (List.mem_range.mpr x.isLt))
    l (List.mem_range.mpr l.isLt)
  simp only [beq_iff_eq,total_eq] at z
  simp only [grid,Fin.ext_iff,Fin.val_mul]
  exact z

end ConductorDescent.Interval.Small.ElevenSites
