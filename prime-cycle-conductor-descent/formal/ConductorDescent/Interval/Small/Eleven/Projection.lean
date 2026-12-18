module

public import ConductorDescent.Interval.Small.Eleven.Orthogonality

/-!
# Integral test vectors and their projections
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


/-- Integer coefficients indexed by eleven times and D exponent classes. -/
abbrev Grid (D : ℕ) := Fin 11 → Fin D → ℤ

/-- Evaluate the integer row at frequency j. -/
@[expose]
noncomputable def projection (r : Fin D → ℤ) (j : Fin D) : ℂ :=
  ∑ i, (r i : ℂ) * tone j i

/-- Dot product with the second row shifted by d exponent classes. -/
@[expose]
noncomputable def innerSum (r s : Fin D → ℤ) (d : Fin D) : ℤ :=
  ∑ i, r i * s (i+d)

theorem paired (r s : Fin D → ℤ) (d : Fin D) :
    ∑ j, projection r j * star (projection s j) * tone j d =
      (D : ℂ) * (innerSum r s d : ℂ) := by
  simp only [projection,star_sum,star_mul',star_intCast,sum_mul]
  simp only [mul_sum,sum_mul]
  rw [sum_comm,innerSum,Int.cast_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have entry (l : Fin D) :
      ∑ j, (r i : ℂ) * tone j i * ((s l : ℂ) * star (tone j l)) * tone j d =
        (r i : ℂ) * s l * (if i+d = l then (D : ℂ) else 0) := by
    rw [← delta,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [entry, mul_ite, mul_zero,sum_ite_eq,mem_univ,ite_true,Int.cast_mul]
  ring

/-- Every row sums to zero on each fibre of multiplication by a nonunit modulo D. -/
@[expose]
def Balanced (C : Grid D) : Prop :=
  ∀ j : Fin D, ¬ j.val.Coprime D → ∀ x : Fin 11, ∀ l : Fin D,
    ∑ i : Fin D, (if i*j = l then C x i else 0) = 0

omit [NeZero D] in
theorem vanish (C : Grid D) (bal : Balanced C) (j : Fin D) (bad : ¬ j.val.Coprime D)
    (x : Fin 11) : projection (C x) j = 0 := by
  have test (l : Fin D) :
      ∑ i : Fin D, (if i*j = l then (C x i : ℂ) * tone j i else 0) = 0 := by
    have eq : ∑ i : Fin D, (if i*j = l then (C x i : ℂ) else 0) = 0 := by
      exact_mod_cast bal j bad x l
    conv_rhs => rw [← zero_mul (root D ^ l.val),← eq,sum_mul]
    apply sum_congr rfl
    intro i _
    split
    next e => rw [tone,e]
    next => rw [zero_mul]
  have all := sum_eq_zero (s := univ) (fun l _ => test l)
  rw [sum_comm] at all
  simpa only [projection,sum_ite_eq,mem_univ,ite_true] using all

end ConductorDescent.Interval.Small.ElevenSites
