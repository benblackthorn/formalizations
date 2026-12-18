module

public import ConductorDescent.Interval.Small.Eleven.TwoCycles

/-!
# Counting supported ordered products on eleven sites
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {n : ℕ} {W : G → ℂ}


variable {S : Finset G}

/-- Sites in S whose right lag from x also belongs to S. -/
@[expose]
noncomputable def line (S : Finset G) (x : G) := S.filter (fun y => x⁻¹*y ∈ S)

omit [Fintype G] in
theorem line_first (S : Finset G) : line S 1 = S := by
  ext
  simp [line]

theorem line_pos (size : Fintype.card G = 11) (big : 6 ≤ S.card) (x : G) :
    1 ≤ (line S x).card := by
  have cap : (S ∪ S.image (x * ·)).card ≤ 11 := (card_le_univ _).trans size.le
  have overlap : (S ∩ S.image (x * ·)).Nonempty := by
    rw [← card_pos]
    have h := card_union_add_card_inter S (S.image (x * ·))
    rw [card_image_of_injective _ (fun _ _ e => mul_left_cancel e)] at h
    omega
  obtain ⟨y,mem⟩ := overlap
  obtain ⟨a,b⟩ := mem_inter.mp mem
  obtain ⟨z,hz,rfl⟩ := mem_image.mp b
  exact card_pos.mpr ⟨_,mem_filter.mpr ⟨a,by simpa only [inv_mul_cancel_left]⟩⟩

theorem line_sum (S : Finset G) : ∑ x, (line S x).card = S.card * S.card := by
  have count (y : G) : ∑ x : G, (if x⁻¹*y ∈ S then 1 else 0) = S.card := by
    let e := (Equiv.inv G).trans (Equiv.mulRight y)
    have h := Equiv.sum_comp e (fun z => if z ∈ S then (1 : ℕ) else 0)
    conv_rhs at h => rw [← card_filter,show univ.filter (· ∈ S) = S by ext; simp]
    exact h
  unfold line
  simp only [card_filter]
  rw [sum_comm]
  simp only [count,sum_const,smul_eq_mul]

theorem supported (size : Fintype.card G = 11) (big : 6 ≤ S.card) (miss : 1 ∉ S) :
    (∑ x ∈ S, (line S x).card) + 10 ≤ S.card * S.card := by
  rw [← line_sum,← sum_add_sum_compl S]
  apply Nat.add_le_add_left
  have base : 1 ∈ Sᶜ := mem_compl.mpr miss
  rw [← add_sum_erase _ _ base,line_first]
  have lo := sum_le_sum (s := Sᶜ.erase 1) (fun x _ => line_pos size big x)
  rw [sum_const,card_erase_of_mem base,card_compl,size,smul_eq_mul,mul_one] at lo
  omega

end ConductorDescent.Interval.Small.ElevenSites
