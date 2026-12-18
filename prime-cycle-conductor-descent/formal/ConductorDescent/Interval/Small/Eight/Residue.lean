module

public import ConductorDescent.Interval.Small.Eight.Incidence
import ConductorDescent.Interval.TriangleNinth

/-!
# A nonconstant profile of cube roots contributes minus one to the ninth-root test
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {v : Fin 8 → Bool × Bool} {e : Fin 8 → Fin 9}


theorem Uniform.residue (h : Uniform v e) :
    test v (fun i => root 9 ^ (e i).val) (probe (root 9) digit) = -1 := by
  let a (i : Fin 8) := high (e i) - if low (e i) = 0 then 1 else 0
  let b (i : Fin 8) := high (e i)
  have step (i j : Fin 8) :
      probe (root 9) digit (root 9 ^ (e i).val / root 9 ^ (e j).val) =
        (if low (e i) = low (e j) + 1 then a i else 0) -
          (if low (e i) = low (e j) + 1 then b j else 0) := by
    rw [carry]
    split <;> simp only [a,b,sub_zero]
  simp only [test,step,mul_sub,sum_sub_distrib,h.outgoing a,h.incoming b]
  simp only [a,b,mul_sub,sum_sub_distrib,h.point]
  ring

theorem Spread.residue {D : Fin 3 → ℂ} {L : Fin 8 → ℂ} (sp : Spread v)
    (eq : ∀ i, L i ^ 3 = D (part i)) (row : IsRow 3 D) (inj : Function.Injective D) :
    test v L (probe (root 9) digit) = -1 := by
  have rep (i : Fin 8) : ∃ j : Fin 9, L i = root 9 ^ j.val := by
    have ninth : L i ^ 9 = 1 := by
      rw [show 9 = 3 * 3 by decide,pow_mul,eq]
      exact row _
    obtain ⟨n,hn,h⟩ := (root_primitive 9 (by decide)).eq_pow_of_pow_eq_one ninth
    exact ⟨⟨n,hn⟩,h.symm⟩
  choose f form using rep
  have e : L = (fun i => root 9 ^ (f i).val) := funext form
  rw [e] at eq ⊢
  exact (sp.uniform eq row inj).residue

theorem Profile.residue {D : Fin 3 → ℂ} {L : Fin 8 → ℂ}
    (form : Profile k v L D) (row : IsRow 3 D) :
    IsRow 3 L ∧ test v L (probe (root 9) digit) = 0 ∨
      test v L (probe (root 9) digit) = -1 := by
  rcases form with ⟨_,r⟩ | ⟨sp,eq,_,_,inj,_⟩
  · exact .inl ⟨r,flat_test r Triangles.cube_ne digit⟩
  exact .inr (sp.residue eq row inj)

theorem Profile.fifth {D : Fin 3 → ℂ} {L : Fin 8 → ℂ}
    (form : Profile k v L D) (row : IsRow 5 D) : IsRow 3 L := by
  rcases form with ⟨_,r⟩ | ⟨_,_,_,_,_,h⟩
  · exact r
  exact (h row).elim

end ConductorDescent.Interval.Small.EightSites
