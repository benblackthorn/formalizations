module

public import RFT41C14BoundaryContract

public section

/- At a unique column label, a zero of the actual input sum kills
   a selected column. A zero of the short row wave kills both
   outputs. Either violates the exact support hypotheses. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

variable {M N Y Z : Layer} {w v l s : Slice}

theorem Wire.apart (h : Wire q M N Y Z w v l s) (hq : IsPrimitiveRoot q 14)
    (ms : M.card = 5) (ns : N.card = 2) (zs : Z.card = 3)
    (full : ∀ t, t ∈ Y ∨ t ∈ Z) (apart : ∀ t, ¬(t ∈ Y ∧ t ∈ Z)) : False := by
  obtain ⟨i,j,ne,pair⟩ := two_keys N ns
  obtain ⟨p,r,pr,miss⟩ := two_keys Mᶜ (by rw [Finset.card_compl,ZMod.card,ms])
  obtain ⟨m,c⟩ := has_mean Z zs
  have single (t : K) := h.alone t (full t) (apart t)
  have rows := fun k hk => h.row_test hq pr miss m k hk (fun t => (single t).2.2.1)
  have col := h.col_test hq ne pair m p
    (Finset.mem_compl.mp (by rw [miss]; simp)) (fun t => (single t).2.2.2)
  have z := forbidden_cross hq Z m zs c i j p r ne pr _ _ _ _
    (rows i (by rw [pair]; simp)) (rows j (by rw [pair]; simp)) col
  rcases z with a|a
  · have dead := h.right_pair hq pr miss m
    rw [a] at dead
    exact (single m).1 ((mul_eq_zero.mp dead).resolve_left (by norm_num))
  · exact (single m).2.1 ((h.left_pair hq ne pair m).trans a)

variable {U V : Mask} {d x : Axis}

theorem Frame.repeated (h : Frame q U V d x) (hq : IsPrimitiveRoot q 14)
    (lt : few U < few V) : (Both V).card = 1 := by
  obtain ⟨ns,ms,zs,_,bound⟩ := h.two hq lt
  by_contra not_one
  have none : (Both V).card = 0 := by omega
  refine (h.toLive.wire hq (major U) (major V)).apart hq ms ns zs ?_ ?_
  · intro t
    rw [← Finset.mem_union,bit_join]
    exact Finset.mem_union.mpr (all_keys V (h.midpoint hq).2 none t)
  · intro t ht
    have yes : t ∈ Both V := by rw [← bit_meet V (major V)]; exact Finset.mem_inter.mpr ht
    have live := Finset.card_pos.mpr (show (Both V).Nonempty from ⟨t,yes⟩)
    omega

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
