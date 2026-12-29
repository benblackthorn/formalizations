module

public import Cyc22GateWave

public section

/- The unreflected complement is used for the kernel test; reversal of
   the two shores is allowed but no new multiplicity is inferred here. -/
noncomputable section
namespace Cyc22.LengthInterface.Boundary.Gate

private theorem erase_move (a : Step) (A : Finset G) (i : G) :
    (move a A).erase (act a i) = move a (A.erase i) := by
  apply Finset.ext
  intro k
  obtain ⟨j,rfl⟩ := (act a).surjective k
  rw [Finset.mem_erase, moved, moved, Finset.mem_erase]
  exact and_congr (not_congr (act a).injective.eq_iff) Iff.rfl

private theorem complement_move (a : Step) (A : Finset G) :
    (move a A)ᶜ = move a Aᶜ := by
  apply Finset.ext
  intro k
  obtain ⟨j,rfl⟩ := (act a).surjective k
  rw [Finset.mem_compl,moved,moved,Finset.mem_compl]

variable {w z : ℂ} {a b : Step} {A V : Finset G}

private theorem clean_deleted (z : ℂ) (A : Finset G) (hv : V.card = 11) :
    Clean z A V ↔ ∀ j ∈ V, Clear z A (V.erase j) := by
  rw [clean_iff z A hv]
  unfold Safe
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [clear_iff, Finset.card_erase_of_mem hj,hv,swap_rank z A (V.erase j)]

theorem clean_move (hz : IsPrimitiveRoot z 22) (align : Aligned w z a b)
    (A : Finset G) (hv : V.card = 11) :
    Clean w A V ↔ Clean z (move a A) (move b V) := by
  rw [clean_deleted w A hv,clean_deleted z (move a A) ((move_card b V).trans hv)]
  constructor
  · intro h k
    obtain ⟨j,rfl⟩ := (act b).surjective k
    rw [moved,erase_move,← clear_move hz align]
    exact h j
  · intro h j hj
    have hi := h (act b j) ((moved b V j).mpr hj)
    rw [erase_move,← clear_move hz align] at hi
    exact hi

theorem solid_move (hw : IsPrimitiveRoot w 22) (hz : IsPrimitiveRoot z 22)
    (align : Aligned w z a b) (ha : A.card = 11) (hv : V.card = 11) :
    Solid w A V ↔ Solid z (move a A) (move b V) := by
  have k (q : ℂ) (B W : Finset G) :
      (∃ f, f ≠ 0 ∧ Fault q B W f) ↔ ¬ Clear q B W := by
    rw [← deficient, clear_iff,not_le]
  unfold Solid
  rw [k,k,whole_iff hw,whole_iff hz,complement_move,complement_move,
    clear_move hz align A V,clean_move hz align A hv,
    clean_move hz (swap_align align) Vᶜ (half_compl ha)]

theorem live_move (hw : IsPrimitiveRoot w 22) (hz : IsPrimitiveRoot z 22)
    (align : Aligned w z a b) (ha : A.card = 11) (hv : V.card = 11) :
    Live w A V ↔ Live z (move a A) (move b V) := by
  rw [live_solid w ha hv,
    live_solid z ((move_card a A).trans ha) ((move_card b V).trans hv),
    solid_move hw hz align ha hv, solid_move hw hz (swap_align align) hv ha]

end Cyc22.LengthInterface.Boundary.Gate
end
