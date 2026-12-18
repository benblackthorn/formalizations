module

public import ConductorDescent.SmallNorm.TernaryRows
import ConductorDescent.SmallNorm.ProjectedCompanions
import ConductorDescent.SmallNorm.Projection

/-!
# Coprime powers on the six signed inventories
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
open SmallNorm.Time.Eleven.Ternary
variable {n : ℕ}


theorem punctures (cop : m.Coprime 3) :
    -(root 3 ^ m) + -(root 3 ^ 2) ^ m = 1 := by
  have h := (root_primitive 3 (by decide)).pow_of_coprime m cop
  have eq := h.geom_sum_eq_zero (by decide)
  rw [← Fin.sum_univ_eq_sum_range,Fin.sum_univ_three] at eq
  norm_num at eq
  rw [pow_right_comm (root 3) 2 m]
  linear_combination -eq

theorem kept (form : Shape k X) (dv : 3 ∣ k) (cop : m.Coprime 105) :
    (X.map (· ^ m)).sum = -1 ∨ (X.map (· ^ m)).sum = 1 := by
  have t := cop.of_dvd_right (by decide : 3 ∣ 105)
  have f := cop.of_dvd_right (by decide : 5 ∣ 105)
  have s := cop.of_dvd_right (by decide : 7 ∣ 105)
  have one : (1 : ℂ) ∈ roots k := one_pow _
  have w : root 3 ∈ roots k := letter_of_dvd dv (root_primitive 3 (by decide)).pow_eq_one
  cases form with
  | triangles ha hb hc eq =>
    left
    rw [eq]
    simp only [Multiset.map_add,Multiset.sum_add,off_block (by decide) dv ha t,
      off_block (by decide) dv hb t,off_block (by decide) dv hc t,
      puncture_power (by decide) dv one t,one_pow,add_zero]
  | fifth fd sd ha eq =>
    left
    rw [eq,Multiset.map_add,Multiset.sum_add,puncture_power (by decide) fd one f,one_pow,
      off_block (by decide) sd ha s,add_zero]
  | seventh fd sd ha eq =>
    left
    rw [eq,Multiset.map_add,Multiset.sum_add,puncture_power (by decide) sd one s,one_pow,
      off_block (by decide) fd ha f,add_zero]
  | mixed sd ha hb eq =>
    right
    rw [eq,Multiset.map_cons,Multiset.sum_cons,one_pow,Multiset.map_add,Multiset.sum_add,
      off_block (by decide) dv ha t,off_block (by decide) sd hb s,add_zero,add_zero]
  | pentagons fd ha hb eq =>
    right
    rw [eq,Multiset.map_cons,Multiset.sum_cons,one_pow,Multiset.map_add,Multiset.sum_add,
      off_block (by decide) fd ha f,off_block (by decide) fd hb f,add_zero,add_zero]
  | exceptional fd ha eq =>
    right
    simp only [eq,Multiset.map_add,Multiset.sum_add,puncture_power (by decide) fd w f,
      puncture_power (by decide) fd (letter_pow (j := 2) w) f,
      off_block (by decide) dv ha t,add_zero,punctures t]

theorem sign (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 11)
    (legal : IsRow k A) (signed : rowSum A = -1 ∨ rowSum A = 1) (cop : m.Coprime 105) :
    rowSum (fun x => A x ^ m) = -1 ∨ rowSum (fun x => A x ^ m) = 1 := by
  have u := kept (shape ho least size legal signed) (least.symm ▸ Nat.minFac_dvd k) cop
  rw [rowBag,Multiset.map_map] at u
  exact u

end ConductorDescent.Interval.Small.ElevenSites
