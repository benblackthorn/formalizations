module

public import ConductorDescent.Interval.SignedAxis

/-!
# Directed edges at the singleton

Record the orientation even if several edges have the same endpoints
in the projected alphabet. At a fixed label of order greater than
three each block gives at most one orientation. If all three blocks
have such an edge, no edge of the triangle can have that label.
-/

public section

namespace ConductorDescent.Interval.SignedEven.Layout

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r : ℕ} {G : Type u} [Fintype G] {A : G → ℂ} {L : Layout k A} {h : ℂ}

variable (L : Layout k A)

/-- One orientation uses the block as source, the other as target. -/
@[expose]
noncomputable def tip (m : ℕ) (e : Fin 3 × Bool) : ℂ :=
  if e.2 then L.label e.1 ^ m else (L.label e.1 ^ m)⁻¹

/-- The possible singleton directions, allowing all three endpoints. -/
@[expose]
noncomputable def marks (h : ℂ) : Finset (Fin 3 × Bool) :=
  univ.filter fun e => L.tip 35 e = h

theorem marks_inj (good : NontrivialRatio h) :
    Set.InjOn (fun e : Fin 3 × Bool => e.1) (L.marks h) := by
  rintro ⟨x,a⟩ hx ⟨y,b⟩ hy e
  have eq := (mem_filter.mp hx).2
  have f := (mem_filter.mp hy).2
  change x = y at e
  subst y
  cases a <;> cases b <;> simp only [tip,Bool.false_eq_true,ite_false,ite_true] at eq f ⊢
  · exact (good.diff (by rw [← f]; exact eq.trans f.symm)).elim
  · exact (good.diff (by rw [← eq]; exact f.trans eq.symm)).elim

theorem marks_bound (good : NontrivialRatio h) : (L.marks h).card ≤ 3 :=
  (card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) (L.marks_inj good)).trans
    (by simp)

theorem marks_rev (h : ℂ) : (L.marks h⁻¹).card = (L.marks h).card := by
  have low (v : ℂ) : (L.marks v).card ≤ (L.marks v⁻¹).card := by
    apply card_le_card_of_injOn (fun e => (e.1,!e.2))
    · rintro ⟨i,b⟩ e
      have eq := (mem_filter.mp e).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      cases b <;> simp [← eq,tip]
    rintro ⟨i,b⟩ _ ⟨j,c⟩ _ e
    simpa using e
  exact le_antisymm (by simpa using low h⁻¹) (low h)

theorem dir_rev (h : ℂ) :
    (directions 35 L.label h⁻¹).card = (directions 35 L.label h).card := by
  have low (v : ℂ) :
      (directions 35 L.label v).card ≤ (directions 35 L.label v⁻¹).card := by
    apply card_le_card_of_injOn Prod.swap
    · rintro ⟨i,j⟩ e
      exact L.rev e
    exact Prod.swap_injective.injOn
  exact le_antisymm (by simpa using low h⁻¹) (low h)

theorem four (hk : 0 < k) (good : NontrivialRatio h) :
    (directions 35 L.label h).card + (L.marks h).card ≤ 4 := by
  have dm := triangle_directions (m := 35) L.label (L.nz hk) good
  have bound := L.marks_bound good
  by_cases all : (L.marks h).card = 3
  · have high : ∀ i, L.label i ^ 35 = h ∨ L.label i ^ 35 = h⁻¹ := by
      have eq : (L.marks h).image Prod.fst = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by
          rw [card_image_of_injOn (L.marks_inj good),all]
          simp)
      intro i
      obtain ⟨⟨j,b⟩,e,l⟩ := mem_image.mp (show i ∈ (L.marks h).image Prod.fst by rw [eq]; simp)
      change j = i at l
      subst j
      have f := (mem_filter.mp e).2
      cases b
      · exact .inr (by simp [← f,tip])
      exact .inl f
    have zero : directions 35 L.label h = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨i,j⟩ e
      have f : L.label i ^ 35 / L.label j ^ 35 = h := (mem_filter.mp e).2
      have hh : h * h ≠ h := fun t => good.ne (mul_left_cancel₀ good.nz
        (t.trans (mul_one _).symm))
      rcases high i with l | l <;> rcases high j with u | u <;> rw [l,u] at f
      · exact good.ne (f.symm.trans (div_self good.nz))
      · exact hh (by simpa [div_eq_mul_inv] using f)
      · apply good.cube
        rw [pow_succ,pow_two,← inv_inv (h*h),show (h*h)⁻¹ = h by
          simpa [div_eq_mul_inv] using f,inv_mul_cancel₀ good.nz]
      exact good.ne (f.symm.trans (div_self (inv_ne_zero good.nz)))
    rw [zero,card_empty]
    omega
  omega

end ConductorDescent.Interval.SignedEven.Layout
