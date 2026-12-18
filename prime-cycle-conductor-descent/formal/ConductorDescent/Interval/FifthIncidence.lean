module

public import ConductorDescent.Interval.FifthTally

/-!
# Directions on the seventh axis

A direction projects to at most one of the six nonidentity
seventh roots. In that case its endpoint labels agree after
taking the thirty-fifth power.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k : ℕ} {G : Type u} [Fintype G] {A : G → ℂ}

theorem Layout.vertex_limit (L : Layout k A) (m : ℕ) (h : ℂ) :
    (L.vertices m h).card ≤ 3 := (card_filter_le _ _).trans_eq (by simp)

theorem Layout.sum_vertices (L : Layout k A) :
    (∑ z ∈ axis 7, (L.vertices 5 z).card) ≤ (L.vertices 35 1).card := by
  unfold vertices
  rw [sum_card_fiberwise_eq_card_filter]
  apply card_le_card
  intro i hi
  have h := (axis_mem (by decide : Nat.Prime 7)).mp (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,by rw [show 35 = 5*7 from rfl,pow_mul,h.2]⟩

theorem Layout.sum_ends (L : Layout k A) :
    (∑ z ∈ axis 7, L.ends 5 z) ≤ 2 * (L.vertices 35 1).card := by
  let f := fun z => (L.vertices 5 z).card
  have e : (∑ z ∈ axis 7, f z⁻¹) = ∑ z ∈ axis 7, f z := by
    refine sum_bij' (fun z _ => z⁻¹) (fun z _ => z⁻¹)
      (fun _ h => axis_inv (by decide) h) (fun _ h => axis_inv (by decide) h)
      (by simp) (by simp) (by simp)
  unfold ends
  rw [sum_add_distrib,e,two_mul]
  exact Nat.add_le_add L.sum_vertices L.sum_vertices

theorem Layout.sum_sides (L : Layout k A) :
    (∑ z ∈ axis 7, (L.sides 5 z).card) ≤ (L.sides 35 1).card := by
  let D := (univ : Finset (Fin 3)).offDiag
  let f := fun e : Fin 3 × Fin 3 => L.label e.1 ^ 5 / L.label e.2 ^ 5
  have eq (z : ℂ) : L.sides 5 z = D.filter fun e => f e = z := by
    ext ⟨i,j⟩
    simp [L.sides_mem,D,f,and_comm]
  simp_rw [eq]
  rw [sum_card_fiberwise_eq_card_filter]
  apply card_le_card
  rintro ⟨i,j⟩ h
  obtain ⟨e,h⟩ := mem_filter.mp h
  have v := ((axis_mem (by decide : Nat.Prime 7)).mp h).2
  refine (L.sides_mem i j).mpr ⟨?_,(mem_offDiag.mp e).2.2⟩
  change (L.label i ^ 5 / L.label j ^ 5) ^ 7 = 1 at v
  rw [div_pow,← pow_mul,← pow_mul] at v
  exact v

end ConductorDescent.Interval.SignedEven
