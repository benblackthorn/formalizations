module

public import ConductorDescent.Interval.Small.Eight.Heptagon
import ConductorDescent.Interval.Realization

/-!
# Two tests modulo three for a balanced lag
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


/-- Sum the weights of the positions of x on the triangle rotated by z, modulo three. -/
@[expose]
noncomputable def probe (z : ℂ) (w : Fin 3 → ZMod 3) (x : ℂ) : ZMod 3 :=
  ∑ i : Fin 3, if x = z * root 3 ^ i.val then w i else 0

theorem power (z : ℂ) (i : Fin 3) : (z * root 3 ^ i.val) ^ 3 = z ^ 3 := by
  rw [mul_pow,pow_right_comm,(root_primitive 3 (by decide)).pow_eq_one,one_pow,mul_one]

theorem at_phase (nz : z ≠ 0) (w : Fin 3 → ZMod 3) (i : Fin 3) :
    probe z w (z * root 3 ^ i.val) = w i := by
  have iff (j : Fin 3) : z * root 3 ^ i.val = z * root 3 ^ j.val ↔ i = j := by
    rw [mul_right_inj' nz]
    exact ⟨fun e => Fin.ext ((root_primitive 3 (by decide)).pow_inj i.isLt j.isLt e),
      fun e => by rw [e]⟩
  simp [probe,iff]

theorem off_phase {x : ℂ} (ne : x ^ 3 ≠ z ^ 3) (w : Fin 3 → ZMod 3) : probe z w x = 0 := by
  have miss (i : Fin 3) : x ≠ z * root 3 ^ i.val := by
    rintro rfl
    exact ne (power z i)
  simp [probe,miss]

theorem one_probe (nz : z ≠ 0) (x : ℂ) :
    probe z 1 x = if x ^ 3 = z ^ 3 then 1 else 0 := by
  by_cases eq : x ^ 3 = z ^ 3
  · have same : (x/z) ^ 3 = 1 := by rw [div_pow,eq,div_self (pow_ne_zero 3 nz)]
    obtain ⟨n,hn,e⟩ := (root_primitive 3 (by decide)).eq_pow_of_pow_eq_one same
    have form : x = z * root 3 ^ n := by rw [e,mul_div_cancel₀ _ nz]
    rw [ite_eq_left eq,form]
    exact at_phase nz 1 ⟨n,hn⟩
  rw [off_phase eq,ite_eq_right eq]

theorem cancels {G : Type*} [Fintype G] {A : G → ℂ}
    (bal : Triangles.Balanced (rowBag A)) (z : ℂ) {w : Fin 3 → ZMod 3}
    (zero : ∑ i, w i = 0) : ∑ j, probe z w (A j) = 0 := by
  have eq (i : Fin 3) : (∑ j, if A j = z * root 3 ^ i.val then w i else 0) =
      ((rowBag A).count z : ZMod 3) * w i := by
    rw [← bal _ _ (power z i),count_rowBag,occurrences,card_filter,Nat.cast_sum,sum_mul]
    simp [ite_mul]
  unfold probe
  rw [sum_comm]
  simp only [eq,← mul_sum,zero,mul_zero]

end ConductorDescent.Interval.Small.EightSites
