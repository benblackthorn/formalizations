module

public import ConductorDescent.Interval.Small.Eight.Carry
import ConductorDescent.Interval.TriangleNinth

/-!
# The incoming and outgoing signed masses agree
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {v : Fin 8 → Bool × Bool} {e : Fin 8 → Fin 9}


/-- For each units digit the sum of the site signs is −1 modulo three. -/
@[expose]
def Uniform (v : Fin 8 → Bool × Bool) (e : Fin 8 → Fin 9) : Prop :=
  ∀ t : Fin 3, ∑ i, (if low (e i) = t then sign (v i) else 0) = -1

theorem Spread.uniform (sp : Spread v) {D : Fin 3 → ℂ}
    (eq : ∀ i, (root 9 ^ (e i).val) ^ 3 = D (part i))
    (row : IsRow 3 D) (inj : Function.Injective D) : Uniform v e := by
  have rep (i : Fin 3) : ∃ j : Fin 3, D i = root 3 ^ j.val := by
    obtain ⟨n,hn,u⟩ := (root_primitive 3 (by decide)).eq_pow_of_pow_eq_one (row i)
    exact ⟨⟨n,hn⟩,u.symm⟩
  choose f form using rep
  have inject : Function.Injective f := by
    intro i j h
    apply inj
    rw [form i,form j,h]
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inject)
  have label (i : Fin 8) : low (e i) = p (part i) := by
    apply Fin.ext
    apply (root_primitive 3 (by decide)).pow_inj (low (e i)).isLt (p (part i)).isLt
    exact (Triangles.by_exponent (e i)).symm.trans ((eq i).trans (form (part i)))
  intro t
  obtain ⟨j,rfl⟩ := p.surjective t
  have total := sp.mass (fun x => if x = j then 1 else 0)
  simpa [label,mul_ite,Equiv.apply_eq_iff_eq] using total

namespace Uniform

theorem point (h : Uniform v e) (t : Fin 3) (u : ZMod 3) :
    ∑ i, sign (v i) * (if low (e i) = t then u else 0) = -u := by
  have l := congrArg (fun z : ZMod 3 => z * u) (h t)
  simpa [sum_mul,ite_mul,mul_ite] using l

theorem outgoing (h : Uniform v e) (p : Fin 8 → ZMod 3) :
    ∑ i, ∑ j, sign (v i) * sign (v j) * (if low (e i) = low (e j) + 1 then p i else 0) =
      -∑ i, sign (v i) * p i := by
  have iff (i j : Fin 8) : low (e i) = low (e j) + 1 ↔ low (e j) = low (e i) - 1 := by
    rw [eq_sub_iff_add_eq,eq_comm]
  simp only [iff,mul_assoc,← mul_sum,h.point,mul_neg,sum_neg_distrib]

theorem incoming (h : Uniform v e) (p : Fin 8 → ZMod 3) :
    ∑ i, ∑ j, sign (v i) * sign (v j) * (if low (e i) = low (e j) + 1 then p j else 0) =
      -∑ j, sign (v j) * p j := by
  rw [sum_comm]
  conv_lhs => arg 2; ext j; arg 2; ext i; lhs; rw [mul_comm]
  simp only [mul_assoc,← mul_sum,h.point,mul_neg,sum_neg_distrib]

end Uniform

end ConductorDescent.Interval.Small.EightSites
