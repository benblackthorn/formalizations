module

public import ConductorDescent.Interval.SquareCuts

/-!
# Midpoints of lag sets

At order twenty-seven a putative four-point support
in which every point is a midpoint has a restricted form.
Translate one midpoint to the identity. The other two
members of its triple are then mutual inverses.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] {S : Finset G}

/-- At every member there is a different point whose reflection also lies
in the set. At order twenty-seven the two endpoints are distinct. -/
@[expose]
def Reflects (S : Finset G) : Prop :=
  ∀ t ∈ S, ∃ x ∈ S, x ≠ t ∧ t * x⁻¹ * t ∈ S

theorem Reflects.move (h : Reflects S) (a : G) :
    Reflects (S.image (a * ·)) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
  obtain ⟨x, hx, ne, other⟩ := h u hu
  refine ⟨_, mem_image_of_mem _ hx, mt mul_left_cancel ne, mem_image.mpr ⟨_, other, ?_⟩⟩
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

variable [Fintype G]

theorem ends_distinct (n : Fintype.card G = 27) {a b : G} (ne : b ≠ a) :
    a * b⁻¹ * a ≠ b := by
  intro e
  have h : (a * b⁻¹) ^ 2 = 1 ^ 2 := by rw [sq, ← mul_assoc, e, mul_inv_cancel, one_pow]
  exact ne ((mul_inv_eq_one.mp (square_inj (p := 7) n h)).symm)

private theorem fourth (n : Fintype.card G = 27) (h : Reflects S)
    (size : S.card = 4) (one : (1 : G) ∈ S) :
    ∃ a k : G, a ≠ 1 ∧ k ≠ 1 ∧ k ≠ a ∧ k ≠ a⁻¹ ∧ S = {1, a, a⁻¹, k} := by
  obtain ⟨a, ha, ne, inv⟩ := h 1 one
  have diff := ends_distinct n ne
  simp only [one_mul, mul_one] at inv diff
  let T : Finset G := {1, a, a⁻¹}
  have card : T.card = 3 := by simp [T, ne, ne.symm, diff.symm]
  have sub : T ⊆ S := by simpa [T, insert_subset_iff] using And.intro one (And.intro ha inv)
  have rem : (S \ T).card = 1 := by rw [card_sdiff_of_subset sub, size, card]
  obtain ⟨k, hk⟩ := card_eq_one.mp rem
  obtain ⟨mem, out⟩ := mem_sdiff.mp (show k ∈ S \ T by rw [hk]; simp)
  simp only [T, mem_insert, mem_singleton, not_or] at out
  refine ⟨a, k, ne, out.1, out.2.1, out.2.2, ?_⟩
  ext x
  have iff := congrArg (x ∈ ·) hk
  simp only [T, mem_sdiff, mem_insert, mem_singleton] at iff
  simp only [mem_insert, mem_singleton]
  grind

private theorem mate (n : Fintype.card G = 27) {k a : G}
    (k1 : k ≠ 1) (ka : k ≠ a) (inS : k * a⁻¹ * k ∈ ({1, a, a⁻¹, k} : Finset G)) :
    k ^ 2 = a := by
  simp only [mem_insert, mem_singleton] at inS
  rcases inS with e | e | e | e
  · have eq := mul_eq_one_iff_eq_inv.mp e
    have ae : a⁻¹ = k⁻¹ * k⁻¹ := (eq_inv_mul_iff_mul_eq.mpr eq)
    simpa only [mul_inv_rev, inv_inv, sq] using (congrArg Inv.inv ae).symm
  · exact (ends_distinct n ka.symm e).elim
  · have eq : (k * a⁻¹) ^ 2 = (a⁻¹) ^ 2 := by rw [sq, ← mul_assoc, e, sq]
    exact (k1 (mul_right_cancel ((square_inj (p := 7) n eq).trans (one_mul _).symm))).elim
  exact (ka (mul_inv_eq_one.mp (mul_right_cancel (e.trans (one_mul _).symm)))).elim

theorem square_shape (n : Fintype.card G = 27) (h : Reflects S)
    (size : S.card = 4) (one : (1 : G) ∈ S) :
    ∃ k : G, k ≠ 1 ∧ k ≠ (k ^ 2)⁻¹ ∧ S = {1, k ^ 2, (k ^ 2)⁻¹, k} := by
  obtain ⟨a, k, ne, k1, ka, ki, eq⟩ := fourth n h size one
  obtain ⟨x, hx, xk, other⟩ := h k (by simp [eq])
  rw [eq] at hx other
  have either : k ^ 2 = a ∨ k ^ 2 = a⁻¹ := by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp only [inv_one, mul_one, ← sq, mem_insert, mem_singleton] at other
      have e : k ^ 2 ≠ 1 := fun t => k1 (square_inj (p := 7) n (t.trans (one_pow _).symm))
      have f : k ^ 2 ≠ k := by simpa [sq] using k1
      exact (other.resolve_left e).imp_right (fun l => l.resolve_right f)
    · exact .inl (mate n k1 ka other)
    · refine .inr (mate n k1 ki ?_)
      simpa only [inv_inv, insert_comm a⁻¹ a] using other
    exact (xk rfl).elim
  rcases either with e | e
  · exact ⟨k, k1, by rw [e]; exact ki, by rw [e, eq]⟩
  exact ⟨k, k1, by rw [e, inv_inv]; exact ka, by rw [e, inv_inv, eq, insert_comm a a⁻¹]⟩

end ConductorDescent.Interval.Nine
