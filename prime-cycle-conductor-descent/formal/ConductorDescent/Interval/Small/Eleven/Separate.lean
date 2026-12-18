module

public import ConductorDescent.Interval.Small.Eleven.AllPowers
import ConductorDescent.SmallNorm.CosetPowers

/-!
# Isolating a coset from the progression of vanishing powers
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


theorem filtered (X : Multiset ℂ) (z : ℂ) :
    (X.filter (fun x => x ^ 105 = z)).sum =
      (X.map fun x => if x ^ 105 = z then x else 0).sum := by
  induction X using Multiset.induction_on with
  | empty => simp
  | @cons x X ih =>
    by_cases e : x ^ 105 = z <;> simp [e,ih]

theorem isolate (X : Multiset ℂ)
    (van : ∀ j : ℕ, (X.map (· ^ (1 + 105*j))).sum = 0) (z : ℂ) :
    (X.filter (fun x => x ^ 105 = z)).sum = 0 := by
  rw [filtered]
  by_cases nz : z = 0
  · have h0 : (fun x : ℂ => if x = 0 then x else 0) = fun _ => 0 := by
      funext x
      split <;> simp_all
    simp [nz,h0]
  let v := fun x : ℂ => x ^ 105 / z
  have eq (x) : x ^ 105 = z ↔ v x = 1 := (div_eq_one_iff_eq nz).symm
  simp only [eq]
  apply eliminate X v (X.map v).toFinset (fun x => x)
  · exact fun x hx _ _ => Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hx)
  intro j _
  have zero := van j
  simp only [pow_add,pow_one,pow_mul] at zero
  simp only [v,div_eq_mul_inv,mul_pow,← mul_assoc,Multiset.sum_map_mul_right,zero,zero_mul]

end ConductorDescent.Interval.Small.ElevenSites
