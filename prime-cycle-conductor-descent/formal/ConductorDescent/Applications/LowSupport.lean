module

public import ConductorDescent.Applications.LowRows

/-!
# Two visible directions force a wide row

A row supported on zero and one other digit has all transitions
in a single pair of opposite nonzero bins or in the zero bin.
-/

public section

namespace ConductorDescent.Nineteen.Low

variable {u : Word}

private theorem thin (h : Good u) (hn : ¬ Wide u) :
    ∃ d : ZMod 5, ∀ i, u i = 0 ∨ u i = d := by
  by_cases hx : ∃ j, u j ≠ 0
  · obtain ⟨j, hj⟩ := hx
    refine ⟨u j, fun i => ?_⟩
    by_contra! hi
    have he : {0, u j, u i} ⊆ Finset.univ.image u :=
      Finset.insert_subset h.zero_mem (Finset.insert_subset (Finset.mem_image_of_mem _ (by simp))
        (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (by simp))))
    have hc := Finset.card_le_card he
    rw [Finset.card_insert_of_notMem (by simp [hj.symm, hi.1.symm]),
      Finset.card_insert_of_notMem (by simp [hi.2.symm]), Finset.card_singleton] at hc
    exact hn hc
  push Not at hx
  exact ⟨0, fun i => Or.inl (hx i)⟩

private theorem hidden {a b : ZMod 5} (h : ∀ i j, u i-u j ≠ a ∧ u i-u j ≠ b) :
    ¬ Visible u a b := by
  rintro ⟨t, _, hs⟩
  have hz (d : ZMod 5) (hd : ∀ i j, u i-u j ≠ d) : hist u t d = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right (hd _ _)
  have ha := hz a (fun i j => (h i j).1)
  have hb := hz b (fun i j => (h i j).2)
  simp [ha, hb] at hs

theorem Both.wide (h : Both u) (hu : Good u) : Wide u := by
  by_contra hn
  obtain ⟨d, hd⟩ := thin hu hn
  have he : ∀ a : ZMod 5,
      (∀ x y : ZMod 5, (x = 0 ∨ x = a) → (y = 0 ∨ y = a) → x-y ≠ 1 ∧ x-y ≠ 4) ∨
      (∀ x y : ZMod 5, (x = 0 ∨ x = a) → (y = 0 ∨ y = a) → x-y ≠ 2 ∧ x-y ≠ 3) := by
    decide +kernel
  rcases he d with ha | hb
  · exact hidden (fun i j => ha _ _ (hd i) (hd j)) h.1
  exact hidden (fun i j => hb _ _ (hd i) (hd j)) h.2

end ConductorDescent.Nineteen.Low
