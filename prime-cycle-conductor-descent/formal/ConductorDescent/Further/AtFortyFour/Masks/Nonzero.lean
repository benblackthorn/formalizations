module

public import ConductorDescent.Further.AtFortyFour.Fibres.Cells

/-!
# A nonzero coefficient

With all moments zero each moving cell is six copies of a single
letter. Both colours would have to occur on at least three fibres.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

variable {G : Type*} [Fintype G] [CommGroup G] {k : Bool} {n : ℕ}
    {H : Higher 3 n G} {f : Chart k G} {w : Frequency}

/-- The fibre indices on which mask `a` is nonempty. -/
@[expose]
def occupiedBy (m : Masks) (a : Bool) : Finset I :=
  univ.filter fun c => m a c ≠ 0

theorem split_fibres (cl : Classified (f.masks H)) (a : Bool) (c : I)
    (yes : f.masks H a c ≠ 0) : f.masks H (!a) c = 0 := by
  obtain ⟨j, hj⟩ := (cl a c).resolve_left yes
  rcases cl (!a) c with e | ⟨t, ht⟩
  · exact e
  have meet : ∀ j t : J, ∃ i : J, i-j ∈ six ∧ i-t ∈ six := by decide +kernel
  obtain ⟨i, h, g⟩ := meet j t
  have eq := ((in_six hj i).mpr h).symm.trans ((in_six ht i).mpr g)
  exact ((by decide : ∀ b : Bool, colour b ≠ colour (!b)) a eq).elim

theorem disjoint_colours (cl : Classified (f.masks H)) :
    Disjoint (occupiedBy (f.masks H) true) (occupiedBy (f.masks H) false) := by
  apply disjoint_left.mpr
  intro c l r
  exact (mem_filter.mp r).2 (split_fibres cl true c (mem_filter.mp l).2)

private theorem per_cell (cl : Classified (f.masks H)) (hw : w.Kills)
    (z : ∀ r ≤ 3^(n+1), ∀ b c, cell w H f b r c = 0) (a : Bool) (c : I) :
    ∃ u : ℕ, (∑ i, if (code H f c i : ZMod 3) = colour a then
      H.root ^ code H f c i else 0) =
      6 * (if f.masks H a c ≠ 0 then H.root ^ u else 0) := by
  by_cases empty : f.masks H a c = 0
  · exact ⟨0, by simp [cell_empty empty, empty]⟩
  obtain ⟨j, hj⟩ := (cl a c).resolve_left empty
  refine ⟨code H f c j, ?_⟩
  rw [ite_eq_left empty, ← Equiv.sum_comp (Equiv.addLeft j)]
  simp only [Equiv.coe_addLeft, in_six hj, add_sub_cancel_left, ← sum_filter,
    filter_mem_eq_inter, univ_inter]
  rw [sum_eq_card_nsmul (b := H.root ^ code H f c j), nsmul_eq_mul,
    show six.card = 6 from rfl]
  · rfl
  intro i hi
  rw [on_six hj hw (fun r hr => z r hr _ _) (j+i) (by rwa [add_sub_cancel_left])]

private theorem three_cells (cl : Classified (f.masks H)) (hw : w.Kills)
    (z : ∀ r ≤ 3^(n+1), ∀ b c, cell w H f b r c = 0) (a : Bool) :
    3 ≤ (occupiedBy (f.masks H) a).card := by
  let s := occupiedBy (f.masks H) a
  choose u hu using per_cell cl hw z a
  have rule := residue_sum H.prime H.primitive (dvd_pow_self _ (Nat.succ_ne_zero n))
    (colour a) (ι := Option G)
  have row := transfer_row H.pair.2.2 (fun x => (H.high x).val) (ζ := H.root)
    (fun _ => rfl) (fun t => if (t : ZMod 3) = colour a then H.root ^ t else 0) rule
  rw [Nat.cast_zero, ite_eq_right (Ne.symm (colour_ne a)), zero_add,
    ← Equiv.sum_comp f.point, Fintype.sum_prod_type] at row
  change (∑ c, ∑ i, if (code H f c i : ZMod 3) = colour a then
    H.root ^ code H f c i else 0) = 0 at row
  simp_rw [hu, ← Finset.mul_sum, ← sum_filter] at row
  have erase : ∑ c : s, H.root ^ u c = 0 :=
    (sum_coe_sort s _).trans ((mul_eq_zero.mp row).resolve_left (by norm_num))
  have count := all_moments H.primitive (k := 0) (by positivity) (fun c : s => u c) erase
  have div : 3 ∣ s.card := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [pascal] using count
  obtain ⟨c, hc⟩ := (f.genuine H).nonempty a
  exact Nat.le_of_dvd (card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩) div

theorem some_cell (cl : Classified (f.masks H)) (hw : w.Kills) :
    ∃ r ≤ 3^(n+1), ∃ b c, cell w H f b r c ≠ 0 := by
  by_contra! z
  have le := card_le_univ (occupiedBy (f.masks H) true ∪ occupiedBy (f.masks H) false)
  rw [card_union_of_disjoint (disjoint_colours cl), Fintype.card_fin] at le
  have := three_cells cl hw z true
  have := three_cells cl hw z false
  omega

end ConductorDescent.FortyFour
