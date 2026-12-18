module

public import ConductorDescent.Interval.Peak.ExitProduct

/-!
# There are at most two lags with only p exits
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Exit

variable {S T : Finset G}

theorem Census.sparse (c : Census p S T) : (lags S T p).card ≤ 2 := by
  rw [← c.equal]
  let D := lags S T (3*p)
  by_cases em : D = ∅
  · change D.card ≤ 2
    simp [em]
  obtain ⟨t,ht⟩ := ne_empty_iff_nonempty.mp em
  let R := fun u : G => D.image (u * ·)
  let I := R t ∩ R t⁻¹
  have upper : R t ∪ R t⁻¹ ⊆ insert 1 (lags S T p) := by
    refine union_subset (image_subset_iff.mpr ?_) (image_subset_iff.mpr ?_)
    · exact fun _ h => c.product ht h
    · exact fun _ h => c.product (reverse_lag ht) h
  have size (u : G) (A : Finset G) : (A.image (u * ·)).card = A.card :=
    card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
  have lower : D.card ≤ I.card + 1 := by
    have h := card_le_card upper
    have b := card_insert_le 1 (lags S T p)
    rw [← c.equal] at b
    have z : (R t ∪ R t⁻¹).card + I.card = D.card + D.card := by
      rw [show I = R t ∩ R t⁻¹ from rfl,card_union_add_card_inter]
      exact congrArg₂ (· + ·) (size _ _) (size _ _)
    change (insert 1 (lags S T p)).card ≤ D.card + 1 at b
    omega
  have both (x : G) (hx : x ∈ I) : t*x ∈ D ∧ t⁻¹*x ∈ D := by
    obtain ⟨l,r⟩ := mem_inter.mp hx
    obtain ⟨u,h,e⟩ := mem_image.mp l
    obtain ⟨v,k,f⟩ := mem_image.mp r
    exact ⟨by simpa only [← f,mul_inv_cancel_left] using k,
      by simpa only [← e,inv_mul_cancel_left] using h⟩
  have sub : I.image (t * ·) ∪ I.image (t⁻¹ * ·) ⊆ D :=
    union_subset (image_subset_iff.mpr fun x h => (both x h).1)
      (image_subset_iff.mpr fun x h => (both x h).2)
  have dis : Disjoint (I.image (t * ·)) (I.image (t⁻¹ * ·)) := by
    rw [disjoint_left]
    intro z a b
    obtain ⟨x,hx,ex⟩ := mem_image.mp a
    obtain ⟨y,hy,ey⟩ := mem_image.mp b
    have left : t^2*z ∈ D := by
      rw [← ey,sq,mul_assoc,mul_inv_cancel_left]
      exact (both y hy).1
    have right : (t^2)⁻¹*z ∈ D := by
      rw [← ex,sq,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
      exact (both x hx).2
    have hit := c.product left (reverse_lag right)
    rw [mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel_right,← sq] at hit
    exact c.fourth ht hit
  have le := card_le_card sub
  rw [card_union_of_disjoint dis,size,size] at le
  change D.card ≤ 2
  omega

end Exit

end ConductorDescent.Interval.Peak
