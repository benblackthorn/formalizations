module

public import ConductorDescent.Applications.ArcFrame
import ConductorDescent.Applications.PentagonInitial

/-!
# Counting both orientations

The unprojected count at the first split gives 8,920,020
choices up to exchange of the two children. Take both orders
to cover the full set of parity arrays.
-/

public section

namespace ConductorDescent.Pentagon.Parity

open Grid


private def start : Stage := ⟨5,1,101,100,16,7,0,false,inputs 5⟩

private theorem base : start.Basis := by constructor <;> decide +kernel

private theorem cover {F : Row} (h : Good F) :
    ∃ x, start.Admits x ∧ (read (start.next x) = F ∨ roll 1 (read (start.next x)) = F) := by
  let : NeZero start.q := inferInstanceAs (NeZero 5)
  obtain ⟨r,hr,hf,_⟩ := first_record h.1 h.2
  have ht : Fits False F := ⟨h.1, False.elim⟩
  have hh : start.turn = true → False := by decide
  obtain ⟨a,x,ha,_,hx,hu⟩ := Stage.oriented base hh ht hr (by decide +kernel) hf
  refine ⟨x, hu, ?_⟩
  have he : read (start.next x) = roll a F := displayed hx.display
  rw [he]
  have hz : (2 : ZMod 2) = 0 := by decide
  rcases ha with rfl | rfl | rfl | rfl
  · exact Or.inl (roll_zero _)
  · right
    funext j
    rw [roll, roll, add_assoc, Nat.cast_one, one_add_one_eq_two, hz, add_zero]
  · exact Or.inl (roll_period _)
  left
  funext j
  rw [roll, show (↑(4 : ℕ) : ZMod 2) = 0 from by decide, add_zero]

theorem upper : ∃ S : Finset Row, S.card ≤ 17840040 ∧ ∀ F, Good F → F ∈ S := by
  classical
  obtain ⟨A, ha, hA⟩ := Count.upper (n := 8920020) base (by decide +kernel)
  let B := A.image (fun x => read (start.next x))
  refine ⟨B ∪ B.image (roll 1), ?_, ?_⟩
  · have hb : B.card ≤ A.card := Finset.card_image_le
    have hc : (B.image (roll 1)).card ≤ B.card := Finset.card_image_le
    exact (Finset.card_union_le _ _).trans (by omega)
  intro F hf
  obtain ⟨x,hx,he⟩ := cover hf
  have hm : read (start.next x) ∈ B := Finset.mem_image.mpr ⟨x, hA x hx, rfl⟩
  rw [Finset.mem_union]
  rcases he with he | he
  · exact Or.inl (he ▸ hm)
  exact Or.inr (Finset.mem_image.mpr ⟨_, hm, he⟩)

end ConductorDescent.Pentagon.Parity
